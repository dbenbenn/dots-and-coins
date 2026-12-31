"""ladder.py samples [US_PER_END] : joint cost of products and of computing the strings in the kernel. Every sampled pair may use any finer setting than the one that fitted; greedy choice of few settings.
A file holds a block of m x m pairs of cells of one setting and region pair, about FILE seconds; strings of its 2m cells are computed once per file. Ends per string: 8 r (disks met by the circle, two ends each)."""
import sys,numpy as np; E=[.002,.05,.3,1.5,4,9,14,28,55.9]; h0=lambda r:max(2e-4,.0216*r) if r<.3 else min(.0054*r,.016); UE=float(sys.argv[2]) if len(sys.argv)>2 else 50; FILE=60.; RF=4
from functools import lru_cache
@lru_cache(None)
def act(nu,far,cn): return sum((max(nb-2,0) if far else nb+min(nb,3))*cn for b in range(nu) for nb in [int(np.clip(np.ceil((1/np.cos(np.pi/6*(b+1)/nu)**2-1)*36-1e-9),0,12))])
@lru_cache(None)
def prods(nu,far): return sum(6*(max(nb-2,0) if far else 2*min(nb,3)+max(nb-3,0)) for b in range(nu) for nb in [int(np.clip(np.ceil((1/np.cos(np.pi/6*(b+1)/nu)**2-1)*36-1e-9),0,12))])
S={}
for l in open(sys.argv[1]):
    w=l.split()
    if len(w)<8 or int(w[0])>7 or w[5]=='none': continue
    p=[float(x) for x in w[5].split(',')]; p+=[1]*(4-len(p)); S.setdefault((int(w[0]),int(w[1])),[]).append((float(w[2]),float(w[3]),tuple(p)))
def cost(r,s,p,i,j,n):
    f,na,nu,ns=p; far=max(r,s)>RF; lg=i<=1; A=(np.log(E[i+1]/E[i])*np.log(E[j+1]/E[j]) if lg else (E[i+1]-E[i])*(E[j+1]-E[j]))*(.5 if i==j else 1); N=A*(r*s if lg else 1)/(f*f*h0(r)*h0(s))/n
    tp=prods(int(nu),far)*ns*(60+.1*na)*1e-6; m=max(1,(FILE/tp)**.5); ts=act(int(nu),far,1)*ns*8*UE*1e-6*(max(r,1)+max(s,1)); return N*tp/3600,N*ts/m/3600          # per pair: 1/m of the strings of each partner
dom=lambda p,q:p[0]<=q[0] and p[1]>=q[1] and p[2]>=q[2] and p[3]>=q[3]
al=sorted({p for v in S.values() for *_,p in v}); X=[(r,s,p,i,j,len(v)) for (i,j),v in S.items() for r,s,p in v]
cd=al+sorted({(f,na,nu,ns) for f in (.5,1,2,4) for na in (64,128,256,512,1024) for nu in (4,8,16,32,64) for ns in (1,4,12)}-set(al)); C=np.array([[sum(cost(r,s,q,i,j,n)) if dom(q,p) else np.inf for q in cd] for r,s,p,i,j,n in X])
own=np.array([cost(r,s,p,i,j,n) for r,s,p,i,j,n in X]).sum(0); print('each pair with its own cheapest setting: products %.0f h, strings %.0f h (%g us per end)'%(*own,UE))
print('free choice among %d settings: %.0f h'%(len(cd),C.min(1).sum())); G=[]; cur=np.full(len(X),1e6)
for k in range(12):
    j=np.minimum(cur[:,None],C).sum(0).argmin(); G.append(cd[j]); cur=np.minimum(cur,C[:,j]); print(k+1,cd[j],'%.0f h'%cur.sum())
b=C[:,[cd.index(g) for g in G]].argmin(1); R={}
for x,q in zip(X,b): a=cost(*x[:2],G[q],*x[3:]); R.setdefault((x[3],x[4]),[]).append(a)
for k,v in sorted(R.items(),key=lambda z:-np.sum(z[1]))[:10]: print('regions',k,'products %.1f h strings %.1f h'%tuple(np.sum(v,0)))
