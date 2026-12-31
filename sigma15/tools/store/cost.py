"""cost.py DIR [G] : thread hours of the pairs for the levels of a state (box/tab/state.py), from times measured with the pair files on 28 December (one thread, loaded bosgame, 2048 angle cells, 40 strings, K = 4):
product and comparison 14 ms, corners + dom 30 ms a rectangle, a cell .57 s; proportional to n log n; mode A has J times the jobs (guess: 2.5). Cells are computed once per block of G x G T cells and setting."""
import sys; sys.path[:0]=['box/tab']; import numpy as np, collections
from grid import *
D=sys.argv[1]; Gs=[int(x) for x in sys.argv[2:]] or [8,32,64]; NS=np.load(D+'/NS.npy'); g=Grid(NS); lev=np.maximum(np.load(D+'/lev.npy'),0); sp=np.load(D+'/sp.npy'); K=len(NS)-1
P=collections.Counter(); Rr=0; H=collections.Counter(); C={G:collections.defaultdict(set) for G in Gs}; cnt={}
def ct(f):
    if f not in cnt: cnt[f]=g.count(f)
    return cnt[f]
J=lambda mo:2.5 if mo=='A' else 1.
sc=lambda n:n*np.log2(n)/(2048*11)
for i in range(K):
    for j in range(i+1):
        st=setting(NS[i],NS[j],lev[i,j]); f,na,nu,ns,DM,PN,mo=st[:7]; fy=st[9] if len(st)>7 else f; m=int(sp[i,j]); a,b=ct(f)[i],ct(fy)[j]; k=cls(NS[i],NS[j]); q=a*b
        if i==j: q=q/2
        n=max(na,1024); P[k]+=q; H[k]+=q*.014*sc(n)*J(mo)/3600; Rr+=(m*m if i!=j else m*(m+1)/2)*.030*n/2048/3600
        for G in Gs: s=C[G][i//G,j//G,n,mo,nu,ns]; s.add((0,f,i)); s.add((1,fy,j))
print('million pairs',{k:round(v/1e6,2) for k,v in P.items()},round(sum(P.values())/1e6,1)); print('hours of products and comparison',{k:round(v,1) for k,v in H.items()},round(sum(H.values()),1)); print('hours corners + dom %.1f'%Rr)
for G in Gs:
    t=0; c=0; mx=0
    for (a,b,n,mo,nu,ns),s in C[G].items(): x=sum(ct(f)[i] for _,f,i in s); mx=max(mx,x); c+=x; t+=x*.57*sc(n)*J(mo)/3600
    print('blocks of %d T cells: %d runs, %d cells computed, %.0f h, largest run %d cells'%(G,len(C[G]),c,t,mx))
