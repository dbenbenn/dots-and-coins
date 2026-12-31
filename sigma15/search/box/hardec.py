"""hardec.py HARD.npz [T.pt]: on the binding triangles of a run, split the pair term's loss: converged -v -> U3 at the nearest grid node (tiles) -> T (fit). Sum of the 3 corners; largest triangles by region"""
import sys; sys.path[:0]=['box','.']; a=sys.argv[1:]; import numpy as np,torch; from fastv import gram; torch.set_num_threads(8); C=np.load(a[0])['C']; T=a[1] if len(a)>1 else 'T72.pt'
rng=np.random.default_rng(0); X=C[:4000]; keep=[]                                  # spread the choice: greedy, at least .15 apart
for x in np.sort(X,1):
    if all(np.abs(np.log(x/y)).max()>.08 for y in keep): keep.append(x)
    if len(keep)==45: break
X=np.array(keep); d=torch.load('U3.pt',weights_only=False); g=d['g']; nf=len(g); U=torch.from_file('U3.raw',shared=True,size=nf*nf*513,dtype=torch.float32).view(nf,nf,513)
sys.argv=['x',T,'box/t0.pt','0','x']; q={}; exec(open('box/train2.py').read().split("if __name__=='__main__'")[0],q)
near=lambda z:g[abs(g-z).argmin()]
Y=np.array([[near(z) for z in x] for x in X]); s=np.sort(Y,1); ok=s[:,2]<=s[:,0]+s[:,1]; X,Y=X[ok],Y[ok]; R=np.unique(Y); G=gram(R,1024,64,2048,4,3).numpy(); k=np.arange(1024); ix=lambda z:int(abs(R-z).argmin()); gi=lambda z:int(abs(g-z).argmin()); res=[]
for y in Y:
    e=u=t=0; Yt=torch.tensor(y[None])
    for c in range(3):
        p,r=y[(c+1)%3],y[(c+2)%3]; th=np.arccos(np.clip((p*p+r*r-y[c]**2)/(2*p*r),-1,1)); h=th/np.pi*512; h0=min(int(h),511); f=h-h0; ev=lambda t:float((G[:,ix(p),ix(r)]*np.cos(k*t)).sum()); e+=ev(th); W=U[gi(p),gi(r)]; u+=(1-f)*float(W[h0])+f*float(W[h0+1])
    full=float(q['lin'](Yt)); S=q['C1']+sum(np.interp(z,q['G1'].numpy(),q['S1'].numpy()) for z in y); res.append((u-e,full-S-u))
res=np.array(res); print('triangles',len(Y),' mean loss: tiles %.2f, fit %.2f; largest: tiles %.2f, fit %.2f'%(*res.mean(0),*res.max(0)))
for y,(p,r) in zip(Y,res): print('  %7.3f %7.3f %7.3f   tiles %5.2f  fit %5.2f'%(*y,p,r))
