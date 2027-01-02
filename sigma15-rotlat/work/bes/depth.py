#!/usr/bin/env python3
"""depth.py D : depth D for every z cell that has no proof and does not run now on either machine (pairs/depth.json), with new sources; then bl.sh push"""
import sys,os,json,re,subprocess
H=os.path.dirname(os.path.dirname(os.path.abspath(__file__))); R=H+'/pairs'; sys.path.insert(0,R); import pbulk
D=int(sys.argv[1]); cfg=json.load(open(R+'/cfg.json')); k=cfg['slices']; busy=set()
for t in (subprocess.run('ps -eo args',shell=True,capture_output=True,text=True).stdout,subprocess.run(['ssh','beelink','ps -eo args'],capture_output=True,text=True,check=True).stdout): busy|=set(m for l in t.splitlines() if re.match(r'\S*/lean -j',l) for m in re.findall(r'PkB_(\w+?)_\d+\.lean',l))   # Lean processes only, not command lines that name a part
new=dict(pbulk.DEPTH); n=[]
for c in cfg['cells']:
    if c['name'] in busy or all(pbulk.proved(R,c,x) for x in pbulk.cuts(c,k)): continue
    new[c['name']]=[D,pbulk.dep(c)[1]]+([pbulk.cuts0(c,k)] if pbulk.cuts0(c,k)!=list(range(0,44,k)) else []); n.append(c)
json.dump(new,open(R+'/depth.new','w')); os.replace(R+'/depth.new',R+'/depth.json'); pbulk.DEPTH=new
for c in n:
    for x in pbulk.cuts(c,k): pbulk.put('%s/src/%s.lean'%(R,pbulk.pm(c,x)),pbulk.part(c,x,pbulk.last(c,k,x),cfg['rows']))
print('depth',D,'for',len(n),'cells; running:',*sorted(busy))
