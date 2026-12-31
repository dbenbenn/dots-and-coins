"""where the loss on clusters comes from: per triangle, T40 / converged -v / U3 (tiles) / T71 (fit), on the worst cluster sets of several sizes"""
import sys; sys.path[:0]=['box','.']; import numpy as np,torch,itertools; from fastv import gram; import phi; torch.set_num_threads(6)
P=np.concatenate([np.load(f)['X'] for f in ('q15.npz','run_u15.npz','run_w15_3.npz')]); D=np.linalg.norm(P[:,:,None]-P[:,None],axis=-1); mx=D.max((1,2)); mn=(D+9*np.eye(15)).min((1,2)); d=torch.load('U3.pt',weights_only=False); g=d['g']; nf=len(g); U=torch.from_file('U3.raw',shared=True,size=nf*nf*513,dtype=torch.float32).view(nf,nf,513)
src=open('box/train2.py').read().split("if __name__=='__main__'")[0]; G={}
for T in ('T40.pt','T71.pt'): sys.argv=['x',T,'box/t0.pt','0','x']; q={}; exec(src,q); G[T]=q
I=np.array(list(itertools.combinations(range(15),3))); k=np.arange(512); rng=np.random.default_rng(0)
for lo,hi in ((0,.03),(.03,.1),(.1,.5),(.5,2)):
    c=np.where((mx>=lo)&(mx<hi)&(mn>1e-3))[0]
    if not len(c): continue
    tr=lambda X:np.stack([np.linalg.norm(X[:,I[:,a]]-X[:,I[:,b]],axis=-1) for a,b in ((1,2),(0,2),(0,1))],-1)
    L=lambda T,t:torch.cat([G[T]['lin'](x) for x in torch.tensor(t.reshape(-1,3)).clamp(min=1e-3).split(200000)]).detach().numpy().reshape(-1,455).mean(1)
    v=L('T71.pt',tr(P[c])); j=c[v.argmax()]; x=P[j]; e=x[:,None]-x[None]; r=np.hypot(e[...,0],e[...,1]); iu=np.triu_indices(15,1); C=gram(r[iu],512,64,1024,8,3).numpy(); at=np.zeros((15,15),int); at[iu]=np.arange(105); at=at+at.T; cv=0; ut=0; n0=lambda q:np.clip(np.searchsorted(g,q),1,nf-1)
    for a in range(15):
        for i,m in itertools.combinations([z for z in range(15) if z!=a],2):
            th=np.arccos(np.clip(np.dot(x[i]-x[a],x[m]-x[a])/(r[a,i]*r[a,m]),-1,1)); cv+=(C[:,at[a,i],at[a,m]]*np.cos(k*th)).sum(); t=int(round(th/np.pi*512)); p,q=[(lambda h:h if g[h]-z<z-g[h-1] else h-1)(int(n0(z))) for z in (r[a,i],r[a,m])]; ut+=float(U[p,q,t])
    S=phi.one_side(r[iu],64,1024,8,3).sum()*13; base=phi.c1()+S/455
    print('diameter %.3f: exact %.2f | tiles U3 %.2f | T71 (old side term) %.2f | T40 %.2f'%(mx[j],base+cv/455,base+ut/455,v.max(),L('T40.pt',tr(P[j:j+1]))[0]),flush=True)
