"""sets.py T.pt [T0.pt]: -G with the smooth bound on the worst known 15-point sets, per triangle: the least max Phi any certificate can reach; where the loss against T0 sits"""
import sys,itertools; a=sys.argv; import numpy as np,torch
z=[np.load(f) for f in ('q15.npz','run_u15.npz','run_w15_3.npz') if __import__('os').path.exists(f)]; X=np.concatenate([w['X'] for w in z if w['X'].shape[1]==15]); I=np.array(list(itertools.combinations(range(15),3))); print('sets',len(X)); dist=lambda x,i,j:np.linalg.norm(x[I[:,i]]-x[I[:,j]],axis=1)
Tri=np.array([np.stack([dist(x,1,2),dist(x,0,2),dist(x,0,1)],1) for x in X]); val={}; src=open('box/train2.py').read().split("if __name__=='__main__'")[0]; cor={}
for T in a[1:]:
    sys.argv=['x',T,'box/t0.pt','0','x']; g={}; exec(src,g); R=torch.tensor(Tri.reshape(-1,3)).clamp(min=1e-3)
    with torch.no_grad(): v=torch.cat([g['lin'](r) for r in R.split(200000)]).numpy().reshape(len(X),-1).sum(1)
    val[T]=v/455; o=np.argsort(-v)[:5]; print(T,'-G per triangle: worst',(v[o]/455).round(2),'(sets',o,'), median %.2f'%np.median(v/455))
if len(a)>2:
    d=val[a[1]]-val[a[2]]; o=np.argsort(-val[a[1]])[:20]; print('loss per triangle on the worst sets: %.2f'%d[o].mean()); Y=X[o]; D=np.linalg.norm(Y[:,:,None]-Y[:,None],axis=-1)[:,*np.triu_indices(15,1)]; h,e=np.histogram(D,[0,.05,.3,1,1.9,2.1,3.3,3.6,4.2,6,9,99]); print('distances in them (per set):',dict(zip(e[:-1],(h/20).round(1))))
