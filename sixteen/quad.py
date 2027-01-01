"""quad.py TABLE: the four-point term of the cubic inequality: T3(x1,x2,x3) = mean over rays of the cubic form in three distinct partners (units 1e-4). Size, change under small moves, truncation in modes, time per triple of distances."""
import numpy as np, sys, time, torch
from tree import inv,W,S,s as SV
import run
T=np.load(sys.argv[1])['tab']; B=run.basis('c',16); co=np.linalg.lstsq(B,T.T,rcond=None)[0].T/15**3; ex=[(a,b) for a in range(4) for b in range(4-a)]; c={e:co[:,i] for i,e in enumerate(ex)}
def T3(R):
    C=[r<=1 for r in R]; v=0.
    for l in range(12):
        A=[r<=SV[l]**-.5 for r in R]; c0,c1,c2=[x*1. for x in C]; a0,a1,a2=[x*1. for x in A]
        v+=W[l]@(6*c[3,0][l]*c0*c1*c2+2*c[2,1][l]*(c0*c1*a2+c0*a1*c2+a0*c1*c2)+2*c[1,2][l]*(c0*a1*a2+a0*c1*a2+a0*a1*c2)+6*c[0,3][l]*a0*a1*a2)
    return v
rng=np.random.default_rng(0); print('margin per quadruple at n = 16: %.2f  (4760/1820); every quadruple has 4 such terms'%(4760/1820))
for lo,hi in ((.05,.5),(.5,2),(2,4),(4,8),(8,16)):
    V=[];E={.003:[],.01:[],.03:[],.1:[]}
    for _ in range(60):
        r=rng.uniform(lo,hi,3); t=rng.uniform(0,2*np.pi,3); X=np.stack([r*np.cos(t),r*np.sin(t)],1); v=T3([inv(*x) for x in X]); V.append(v)
        for d in E: Y=X+d*rng.normal(0,1,(3,2))/2**.5; E[d].append(T3([inv(*x) for x in Y])-v)
    print('distances %.2f-%.2f: mean %.2f, spread %.2f; change (rms, max) for moves of'%(lo,hi,np.mean(V),np.std(V)),' '.join('%g: %.2f %.2f;'%(d,np.std(e),np.abs(e).max()) for d,e in E.items()),flush=True)
torch.set_num_threads(1); nf=24*12*3
for K in (128,256):
    a,b,cc=[torch.randn(48,2*K+1,dtype=torch.complex64) for _ in range(3)]; idx=(-(torch.arange(-K,K+1)[:,None]+torch.arange(-K,K+1)[None])).clamp(-K,K)+K; t=time.time()
    H=torch.zeros(2*K+1,2*K+1,dtype=torch.complex64)
    for f in range(48): H+=a[f][:,None]*b[f][None]*cc[f][idx]
    torch.fft.fft2(H); t=time.time()-t; print('modes %d: %.3f s per triple of distances for %d functions (one thread, float), all %d^2 angles'%(K,t*nf/48,nf,2*K+1))
