"""is -v at tiny distances converged? Gram values with more sub-bands and bins, against U3 and the midpoint levels of the samplers"""
import sys; sys.path.insert(0,'box'); import numpy as np,torch; from fastv import gram; torch.set_num_threads(8)
d=torch.load('U3.pt',weights_only=False); g=d['g']; nf=len(g); U=torch.from_file('U3.raw',shared=True,size=nf*nf*513,dtype=torch.float32).view(nf,nf,513)
i=[int(abs(g-r).argmin()) for r in (.002,.01,.04,.1)]; R=g[i]; ts=[0,40,171,300,480]; k=np.arange(512)
def show(nm,f): print(nm); [print('   r=s=%.4f:'%R[a],[round(float(f(a,a,t)),2) for t in ts],'  with .1:',[round(float(f(a,3,t)),2) for t in ts]) for a in range(4)]
show('U3 (with losses)',lambda a,b,t:U[i[a],i[b],t])
for nu,ns in ((64,2),(64,8),(64,32),(192,32)):
    C=gram(np.r_[R,1.],512,nu,1024,ns,4)
    show('-v, bins %d bands x%d'%(nu,ns),lambda a,b,t:(C[:,a,b].double().numpy()*np.cos(k*t*np.pi/512)).sum())
