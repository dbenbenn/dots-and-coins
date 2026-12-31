import sys,json,os
S='/home/claude/claude/disk42-search/fifteen/lean/native/store'; sys.path.insert(0,S); sys.argv=['drive.py','none','/tmp/sigma15-native/gen/plan']; exec(compile(open(S+'/drive.py').read().replace('__file__',repr(S+'/drive.py')),'d','exec'))
R=runpy.run_path(S+'/rule.py'); q=Pl(R); p=plan(); rg=np.random.default_rng(5); K={}; F=[]
for f in p['files']: K.setdefault((f['set'],f['h'],f['hy']),[]).extend(tuple(c) for c in f['cells'] if c[1]>=0)
KG=dict(CA2=.8,DE2=.3,DC2=.15,AA3=1.,BB4=1.); HH=dict(CA2=1.4,DE2=1.6,DC2=1.,AA3=.6,BB4=.9)
for k,L in sorted(K.items()):
    if k[0] not in KG: continue
    V=q.bands(k,L,'y',HH[k[0]],KG[k[0]]); V=[f for f in V if .7*HH[k[0]]<f['hours']<1.15*HH[k[0]]] or V; f=max([V[i] for i in rg.permutation(len(V))[:8]],key=lambda f:sum(q.sides(k,f['cells'],f['parts'])[0].values())); X,Z,n=q.sides(k,f['cells'],f['parts']); F.append(dict(f,set=k[0],h=k[1],hy=k[2],name='m'+k[0])); print(k,'%.2f h kept %.2f GB, x %d y %d products %d ch %d'%(f['hours'],f['gb'],sum(X.values()),sum(Z.values()),n,f['ch']),len(V))
z='/tmp/sigma15-native/gen/zv/plan.json'; o=json.load(open(z)); o['files']=[f for f in o['files'] if f['name'][0]!='m']+F; json.dump(o,open(z,'w'))
