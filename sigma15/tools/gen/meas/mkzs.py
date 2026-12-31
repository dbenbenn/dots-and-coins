import sys,json
S='/home/claude/claude/disk42-search/fifteen/lean/native/store'; sys.path.insert(0,S); sys.argv=['drive.py','none','/tmp/sigma15-native/gen/plan']; exec(compile(open(S+'/drive.py').read().replace('__file__',repr(S+'/drive.py')),'d','exec'))
R=runpy.run_path(S+'/rule.py'); q=Pl(R); p=json.load(open(D+'/plan-sample.json')); full=plan(); rg=np.random.default_rng(21); nb=1000
def add(nm,k,C,X,B):
    h=q.cost(k,C,X); p['files'].append(dict(name=nm,set=k[0],h=k[1],hy=k[2],cells=[list(c) for c in C],parts=X,keep='y',ch=R['chunk'](k[0],'y'),block=B,hours=float(h[0]),gb=float(h[1]))); print(nm,len(C),'%.2f h'%h[0])
for s,n in (('AA3',9),('BA3',4),('BB4z',3),('BB4y',3)):
    have={tuple(c) for f in p['files'] if f['set']==s for c in f['cells']}; F=[f for f in full['files'] if f['set']==s]; k=(s,F[0]['h'],F[0]['hy']); L=sorted({tuple(c) for f in F for c in f['cells'] if c[1]>=0}-have); C=[L[i] for i in rg.choice(len(L),min(n,len(L)),replace=False)]; X=[]
    for c in C: m=q.sp(*c); a=int(rg.integers(m)); X.append([*c,a,a+1,(b:=int(rg.integers(a+1 if c[0]==c[1] else m))),b+1])
    add('x'+s,k,C,X,list(range(nb,nb+len(C)))); nb+=100
o=[f for f in json.load(open('/tmp/sigma15-native/gen/bx/plan.json'))['files'] if f['name']=='sDC2_39'][0]; T=[(c,b) for c,b in zip(o['cells'],o['block']) if 2.2<q.Y[c[1]]<4.2 and c[1]>=0]; F=[f for f in full['files'] if f['set']=='DC2'][0]; C=[c for c,_ in T]; S_={tuple(c) for c in C}
add('xDC2',('DC2',F['h'],F['hy']),C,[x for x in o['parts'] if tuple(x[:2]) in S_],[b for _,b in T])
p['sets']={s:full['sets'][s] for s in {f['set'] for f in p['files']}}; p['files'].sort(key=lambda f:-f['hours']); Z='/tmp/sigma15-native/gen/zs'
for x in ('c','lib','log','row','so','src'): os.makedirs(Z+'/'+x,exist_ok=True)
for x in ('ix.bin','meta.json','rz.bin','tv.bin','libsto.so'):
    if not os.path.lexists(Z+'/'+x): os.symlink(os.path.realpath('/tmp/sigma15-native/fin/'+x),Z+'/'+x)
json.dump(p,open(Z+'/plan.json','w')); print(len(p['files']),'files %.1f h'%sum(f['hours'] for f in p['files']))
