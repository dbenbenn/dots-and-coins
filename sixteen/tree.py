"""tree.py FILE COUNT: triangle-cost lower bounds with a tree of partners chosen per (point, level), on given sets.
[N>=1] >= 1 - sum_j B_j + sum_{edges} B_j B_l   (B_j: partner j reaches the circle but not the level; needs M >= 1)
[N>=1] >= 2/(m+1) (sum_{J} A_j - sum_{pairs of J} A_j A_l / m), any m >= 1, any set J of partners (Dawson-Sankoff; A_j: partner j reaches the level)
NOT valid (used by mistake at first): sum A - sum over a tree; Hunter's bound is an upper bound of the union."""
import numpy as np, sys
from scipy.sparse.csgraph import minimum_spanning_tree
from base import const, S3
L=12; S=8192; i=np.arange(S); al=2*np.pi*(i+.5)/S; u=(2*((i*0.6180339887498949)%1)-1)*np.pi/6; hx=1/np.cos(u)**2; s=1+(np.arange(L)+.5)/36; W=np.pi*np.clip((hx-(s[:,None]-1/72))*36,0,1)/36*1e4/S
LAT=np.array([(2*a+b,S3*b) for a in range(-2,3) for b in range(-2,3)]); ca,sa,cu,su=np.cos(al),np.sin(al),np.cos(u),np.sin(u)
def inv(x,y):
    X=ca*x-sa*y; Y=sa*x+ca*y; b=np.rint(Y/S3); Y=Y-b*S3; X=X-b; X=X-2*np.rint(X/2); m=np.zeros(S)
    for p,q in LAT: a=X+p; c=Y+q; m=np.maximum(m,2*(cu*a+su*c)/(a*a+c*c+1e-12))
    return m
def mst(E): return -minimum_spanning_tree(-np.triu(E,1)-1e-9*np.triu(np.ones_like(E),1)).sum()
def star(E): return (E.sum(1)-np.diag(E)).max()
def ds(E):                                     # greedy over subsets J, all m
    p=np.diag(E); n=len(p); best=0.
    for m in range(1,6):
        J=[]; cur=0.; g=2/(m+1)*p.copy()
        while True:
            j=int(np.argmax(np.where(np.isin(np.arange(n),J),-1,g)))
            if j in J or g[j]<=0: break
            J.append(j); cur+=g[j]; g=g-2/(m*(m+1))*E[j]
        best=max(best,cur)
    return best
def value(X):
    n=len(X); tot=np.zeros(4)
    for k in range(n):
        R=np.array([inv(*(X[j]-X[k])) for j in range(n) if j!=k]); C=R<=1; m0=~C.any(0); TB=TS=0; ls=[]
        for l in range(L):
            A=(R<=s[l]**-.5); w=W[l]; Bm=C&~A; ex=w@(A.any(0)); A=A.astype(float); Bm=Bm.astype(float); PA=(A*w)@A.T; PB=(Bm*w)@Bm.T
            t1=w.sum()-np.trace(PB)+mst(PB); t2=ds(PA); s1=w.sum()-np.trace(PB)+star(PB); s2=t2
            tot+=[ex,ex+w@m0,max(t1,t2),max(s1,s2)]
    return const(n)+tot
if __name__=='__main__':
  f=np.load(sys.argv[1]); X=f['X']; m=int(sys.argv[2]); V=f['v'] if 'v' in f.files else f['G'] if 'G' in f.files else const(X.shape[1])+f['F']@f['q']; o=np.argsort(V)[:4*m:4]
  for i in o: x=X[i]; print('set value here %.0f'%V[i],'| exact %.0f  exact+[M=0] %.0f  best tree %.0f  best star %.0f'%tuple(value(x)),flush=True)
