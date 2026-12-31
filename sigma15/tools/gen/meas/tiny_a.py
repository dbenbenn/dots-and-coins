import sys,json
S='/home/claude/claude/disk42-search/fifteen/lean/native/store'; sys.path.insert(0,S); sys.argv=['drive.py','none','/tmp/sigma15-native/gen/plana']; exec(compile(open(S+'/drive.py').read().replace('__file__',repr(S+'/drive.py')),'d','exec'))
R=runpy.run_path('/tmp/sigma15-native/gen/rule_a.py'); q=Pl(R); p=plan(); rg=np.random.default_rng(8); K={}
for f in p['files']: K.setdefault((f['set'],f['h'],f['hy']),[]).extend(tuple(c) for c in f['cells'] if c[1]>=0)
F=[]
for k,L in sorted(K.items()):
    b=None
    for i in rg.permutation(len(L))[:12]:
        c=L[i]; s=q.sp(*c); a=int(rg.integers(s)); e=int(rg.integers(a+1 if c[0]==c[1] else s)); X=[[*c,a,a+1,e,e+1]]; h=float(q.cost(k,[c],X)[0])
        if b is None or abs(h-.05)<abs(b['hours']-.05): b=dict(name='u'+k[0],set=k[0],h=k[1],hy=k[2],cells=[c],parts=X,keep='y',ch=R['chunk'](k[0],'y'),hours=h,gb=0.)
    F.append(b)
json.dump(dict(p,files=F),open('/tmp/sigma15-native/gen/zw/plan.json','w')); print(len(F),'files %.2f h'%sum(f['hours'] for f in F))
