import json,collections,os,sys
LIST,OUT,TAG=sys.argv[1:4]; SK={tuple(map(int,c.split(','))) for c in sys.argv[4:]}
exec(open('/tmp/sigma15-native/cost1.py').read().split("for f in p['files']")[0])
L=json.load(open(LIST)); last={}; import glob
FF=list(p['files'])
for k in sorted(glob.glob('/tmp/sigma15-native/finP*[0-9]/plan.json')):
    if k!='/tmp/sigma15-native/%s/plan.json'%OUT: FF+=[f for f in json.load(open(k))['files'] if f.get('patch') and f['name'] not in {g['name'] for g in p['files']}]
for f in FF:
    l=int(f.get('patch') or 0)
    for c in map(tuple,f['cells']):
        if c not in last or last[c][0]<l: last[c]=(l,f['set'],f['h'],f['hy'],f['name'])
NX=dict(DE2='DE3',DC2='DC3',DD2='DD3',CA2='CA3',CB2='CB3',CC2='CC3',BB2='BB3',BB3='BB4',BA1='BA2',BA2='BA3',BA2x='BA3x',BB3y='BB4y',BB3x='BB4x',BB3z='BB4z',CB3='CB4',CB4='CB5',CC3='CC4',CC4='CC5',DC3='DC5',DC4='DC5',DD3='DD5',DD4='DD5',CB4y='CB5y',CB3y='CB4y',CB2y='CB3y',CA3='CA4',BB1y='BB2y',BB1x='BB3x',BB2x='BB3x',BB2y='BB3y')
def half(h,cap):
    t=str(h).split('~')[0]; t_=t.endswith('t'); v=float(t.rstrip('t')); v=min(v/2,cap); return ('%.10g'%v)+('t' if t_ else '')
by=collections.defaultdict(list)
for x in L:
    c=(x[0],x[1])
    if c==(0,0) or c in SK: continue
    l,s,h,hy,n=last[c]; by[l,s,h,hy].append(c)
files=[]
for (l,s,h,hy),A in by.items():
    q=NX.get(s,s); q=q if q in p['sets'] else s; cap=.25 if q[0] in 'CD' else 1.; hh=(half(h,cap),half(hy,cap)); A=sorted(A); x=cost(q,*hh,A); files.append(dict(name='P%s_%d'%(TAG,len(files)),set=q,cells=A,h=hh[0],hy=hh[1],keep='y' if x['kepty']<=x['keptx'] else 'x',ch=R.chunk(q,'x'),hours=float(x['hours']+x['usex']),gb=float(min(x['keptx'],x['kepty'])),patch=l+1,parts=None)); print(files[-1]['name'],'level',l+1,s,h,hy,'->',q,hh,A,round(files[-1]['hours'],2))
D='/tmp/sigma15-native/'+OUT; os.makedirs(D+'/log',exist_ok=True)
for x in ('c','ix.bin','lib','libsto.so','meta.json','row','rz.bin','so','src','tv.bin'):
    if not os.path.exists(D+'/'+x): os.symlink('/tmp/sigma15-native/fin/'+x,D+'/'+x)
files.sort(key=lambda f:f['hours']); json.dump({**p,'files':files},open(D+'/plan.json','w')); print(len(files),'files',round(sum(f['hours'] for f in files),1),'h')
