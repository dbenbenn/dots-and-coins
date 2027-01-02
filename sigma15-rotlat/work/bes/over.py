#!/usr/bin/env python3
"""over.py [FACTOR] : the alarm of the bulk run. Prints every running Lean job (both machines) that has used more than FACTOR (default 3) times its estimate.
Pair parts: hours.json per cell, shared out to the parts as in table.py, in thread hours (elapsed time x threads); scan parts: the estimate in plan.json, at least 15 min; probe and hard roots: 1 thread hour; tests of scan blocks like their part.
Parts named in pairs/over-ok.txt (looked at, may go on; `NAME FACTOR`) get the factor written there."""
import json,os,re,subprocess,sys
H=os.path.dirname(os.path.dirname(os.path.abspath(__file__))); F=next((float(x) for x in sys.argv[1:] if x!='-v'),3)
est=json.load(open(H+'/data/hours.json')); c=json.load(open(H+'/pairs/cfg.json')); D=json.load(open(H+'/pairs/depth.json')); pl=json.load(open(H+'/scans/plan.json')); K0={x['name']:x['K'] for x in c['cells']}
Q={q['id']:q['est'] for p in pl.values() for q in p['parts']}; ok=dict(l.split() for l in open(H+'/pairs/over-ok.txt') if l.strip()) if os.path.exists(H+'/pairs/over-ok.txt') else {}
def part(n,k):
    v=D.get(n); K=v[2] if isinstance(v,list) and len(v)>2 else list(range(0,44,c['slices'])); g={a:sum((12 if s==0 else 2.5 if s<5 else 1 if s<16 else .5 if s<30 else 3) if len(K)>2 else 1 for s in range(a,b)) for a,b in zip(K,K[1:]+[44])}   # cost by slice as measured on the merged J cell
    e=est.get(n,est[''][K0[n]] if n in K0 else 3); return e*g.get(k,1)/sum(g.values())
def sec(t):
    d,_,r=t.rpartition('-'); s=0
    for x in r.split(':'): s=60*s+int(x)
    return s+86400*int(d or 0)
for host,cmd in (('bosgame',['ps','-eo','etime,args']),('beelink',['ssh','-o','ConnectTimeout=15','beelink','ps -eo etime,args'])):
    for l in subprocess.run(cmd,capture_output=True,text=True).stdout.splitlines():
        t,_,a=l.strip().partition(' ')
        m=re.search(r'rotlat\S*/(?:pairs|scans)/src/((Pk|Bk)\w+)\.lean$',a.strip())
        if not m or '/bin/lean ' not in a: continue
        n=m[1]; j=re.search(r' -j (\d+)',a); h=sec(t)/3600*(int(j[1]) if j else 1)
        if r:=re.match(r'PkB_(\w+)_(\d+)$',n): e=part(r[1],int(r[2]))
        elif r:=re.match(r'Bk[BT]_(\w+)$',n): e=max(.25,Q.get(r[1],0)/3600)
        else: e=1
        f=float(ok.get(n,F)); s='%s %s: %.1f thread h, estimate %.1f'%(host,n,h,e)
        if '-v' in sys.argv: print(' ',s)
        if h>f*e: print('OVER',s)
