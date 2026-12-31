"""cost.py DIR : CPU hours of the integer checker for a state of the tables (box/tab/state.py), with measured times of the kernel (see lean/RESUME.md): strings once per cell of distances and setting, products per pair of cells.
Times on a loaded bosgame (28 threads busy): PM ms per large product of 512 tiles (nine per product of the rule), ARC ms per arc of a piece, X0 s per cell for the check of the model"""
import sys,os; sys.path[:0]=['box/tab','exact/int']; import numpy as np; from grid import *
PM,ARC,X0=.1,3.,2.
import files as F
Kn,_=F.rule()
def nb(nu,b): return int(np.clip(np.ceil((1/np.cos(np.pi/6*(b+1)/nu)**2-1)*36-1e-9),0,12))
def prods(nu,ns,far):
    """products of the rule with a nonzero coefficient; far: N N' with a negative one"""
    t=0
    for b in range(nu):
        for l in range(nb(nu,b)):
            for a in (0,1):
                for c in (0,1): k=Kn[l][a][c]; t+=ns*(k!=0 if not far else (a==c==1 and k<0))
    return t
# my settings per class: step f (as in the ladder) -> tiles, directions, sub-bands; pieces of a cell on that grid (partners of a distance < .3 have few pieces, cells below .3 fine ones)
def my(c,f): return ((512 if f>=.5 else 1024),8,1) if c=='CC' else ((512,8,1) if f>.25 else (512,16,1) if f>.06 else (1024,16,2)) if c=='BB' else (512,16,2)
def pieces(nu,f,r,ns=1): return 1478*2 if nu==16 and ns==1 else 199 if nu==8 and r>=4 and f>=.5 else (548*2 if f>=.5 else 1942*(2 if r<4 else 1)) if nu==8 else 3825*2 if r<.3 or f<.5 else 371*(2 if r<4 else 1)
def main(d):
    NS=np.load(d+'/NS.npy'); lev=np.maximum(np.load(d+'/lev.npy'),0); g=Grid(NS); K=g.K; D={}; use={}
    for i in range(K):
        for j in range(i+1): c=cls(NS[i],NS[j]); D.setdefault((c,int(lev[i,j]),bool(NS[i]>=4)),[]).append((i,j))
    P=S=0; tot=0
    for (c,l,far),q in sorted(D.items()):
        f=LAD[c][l][0]; n,nu,ns=my(c,f); m=g.count(f); q=np.array(q); N=(m[q[:,0]]*m[q[:,1]]*np.where(q[:,0]==q[:,1],.5,1)).sum(); p=prods(nu,ns,far); h=N*p*9*PM*(n/512)**1.15*1e-3/3600; P+=h; tot+=N
        for i in set(q.ravel()): use[(f,n,nu,ns,i)]=pieces(nu,f,(NS[i]+NS[i+1])/2,ns)
        print('%s level %d far %d: %8.0f pairs, %d products each, %6.1f h'%(c,l,far,N,p,h))
    C={}
    for (f,n,nu,ns,i),pc in use.items(): r=(NS[i]+NS[i+1])/2; k=g.count(f)[i]; z=C.setdefault((f,n,nu,ns),[0,0]); z[0]+=k; z[1]+=k*(X0+pc*max(3.9*r,6)*ARC*1e-3)/3600
    for k,z in sorted(C.items()): print('cells for step %g, %d tiles, %d x %d bins: %6d cells, %6.1f h'%(*k,*z)); S+=z[1]
    print('%.2f million pairs: products %.0f h, strings %.0f h'%(tot/1e6,P,S))
if __name__=='__main__': main(sys.argv[1])
