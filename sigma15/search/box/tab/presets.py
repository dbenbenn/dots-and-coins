"""presets.py n,nu,ns,f : which preset of positive products is best, by region of the two distances: mean over the angle (corner maximum) of the bound; F none, P bands 1, 2 of D N' and N D', Q all bands of them, A all. Samples random pairs (seed 0)."""
import sys; sys.path[:0]=['box/tab']; from gram import *; n,nu,ns=map(int,sys.argv[1].split(',')[:3]); f=float(sys.argv[1].split(',')[3]); torch.set_num_threads(4); rng=np.random.default_rng(0); E=[.02,.1,.3,.7,1.2,1.7,2.1,2.8,4]
x=np.sort(np.concatenate([rng.uniform(a,b,4) for a,b in zip(E[:-1],E[1:])]+[[2,3.4641]])); c=[(max(1e-5,v-h0(v)*f/2),v+h0(v)*f/2) for v in x]; Z=Strings(c,n,nu,ns,0,P=4,DM=6); I=list(range(len(x))); g=np.searchsorted(E,x,'right')-1; K=len(E)-1; O={}
for m in 'FPQA': M,L=Z.bound(I,Z,I,mode=m); O[m]=(M.amax((2,3))+L).numpy().mean(-1)
o=np.stack([O[m] for m in 'FPQA']); b=o.min(0); print('mean excess over the best preset, F P Q A')
for i in range(K): print('%-4g'%E[i],' | '.join(' '.join('%.2f'%(o[k]-b)[np.ix_(g==i,g==j)].mean() for k in range(4)) for j in range(i+1)),flush=True)
