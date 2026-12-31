"""scan.py far "distances" "f,.." "na,nu,ns;.." : mean and largest loss for all pairs of the distances and all settings -> box/tab/scan_<far>.npz ; prints the means"""
import sys; sys.path[:0]=['box/tab']; import numpy as np,gram; from gram import *
far=int(sys.argv[1]); R=[float(x) for x in sys.argv[2].split(',')]; F=[float(x) for x in sys.argv[3].split(',')]; SH=[tuple(map(int,x.split(','))) for x in sys.argv[4].split(';')]; cs=[cell(r,f*h0(r)) for f in F for r in R]; n=len(R)
for sh in SH:
    Z=Strings(cs,*sh,far); 
    for fi,f in enumerate(F):
        I=list(range(fi*n,fi*n+n)); _,L=Z.bound(I,Z,I,parts=True); T=sum(L.values()).mean(-1).numpy(); P={k:v.mean(-1).numpy() for k,v in L.items()}
        print('SET',f,*sh,' '.join('%g/%g:%.2f(%.2f,%.2f)'%(R[i],R[j],T[i,j],P['cov'][i,j],P['dist'][i,j]) for i in range(n) for j in range(i+1) if (max(R[i],R[j])>4)==bool(far)),flush=True)
