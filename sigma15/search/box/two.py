"""two.py: the pair (2,2) near theta = pi: -v converged and the losses by part, against tile sizes"""
import sys,os; sys.path[:0]=['box','.']; import numpy as np,torch; from fastv import gram; torch.set_num_threads(4)
s=open('box/win.py').read(); A=s.index('import sys,os,time'); B=s.index('g=[];cl=[]'); sys.argv=['x','x']; G={}; exec(s[A:B],G); exec(s[s.index('K1=[np.array'):s.index('SUB=1')]+open('box/feats4.py').read(),G); torch.set_num_threads(4); G['SUB']=1
c=np.array([3.99,3.995,3.998,3.999,4.0]); 
for r in (1.9999999,2.0000001,2.002):
    th=np.arccos(np.clip(1-c**2/(2*r*r),-1,1)); print('r = s = %.7f, third side'%r,c)
    for a in ((1024,64,4096,4),(4096,128,16384,8)): X=gram(np.array([r]),a[0],a[1],a[2],a[3],4)[:,0,0].numpy(); print('   -v (modes %d, bins %d, cells %d, bands x%d)'%a,(np.cos(np.outer(th,np.arange(a[0])))@X).round(2)); ex=np.cos(np.outer(th,np.arange(a[0])))@X
    for h,nu,na,ns,bt in ((1e-6,64,16384,1,0),(1e-6,64,16384,1,1),(1e-6,64,16384,4,0),(1e-6,256,16384,1,0),(1e-6,256,16384,4,0),(1e-6,64,4096,4,0),(5e-4,64,16384,1,0),(5e-4,256,16384,4,0)):
        G['BETW']=bt; gg=np.array([r-h,r,r+h]); 
        if abs(r-2)<1e-6: gg=np.array([r-1e-8,r,r+(h if r>2 else 1e-8)])
        G['g']=gg; G['nf']=3; P=torch.zeros(na//2+1)
        for b in range(nu): x,S=G['feats'](np.array([1]),np.pi/6*b/nu,np.pi/6*(b+1)/nu,na,ns,1/nu); P+=(x[:,0]*S*x[:,0]).sum(1)
        P[1:-1]*=2; print('   step %.0e bins %3d cells %5d bands x%d between-angles %d: loss'%(h,nu,na,ns,bt),(np.cos(np.outer(th,np.arange(len(P))))@P.numpy()-ex).round(2),flush=True)
