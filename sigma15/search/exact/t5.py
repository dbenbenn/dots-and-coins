"""t5.py r s SECS : intrinsic losses (error terms of the string computation off) by setting; fits against nothing, prints mean/max"""
import sys; sys.path[:0]=['exact','box','.']; from pair import *; import time; t0=time.time()
r,s,S=map(float,sys.argv[1:4]); LIB.setmask(0); o=['(%g, %g)'%(r,s)]
for f,na,nu in ((1,1024,16),(2,1024,16),(4,1024,16),(8,1024,16),(4,512,8),(4,512,16),(4,512,32),(4,2048,16),(4,2048,32)):
    if time.time()-t0>S: break
    M,L=bound(cell(r,f*h0(r)),cell(s,f*h0(s)),nu,na,None,K=(2,1),P=8,DM=3,SF=0.); T=sum(L.values()); o.append('  f %g na %d nu %d: loss mean %.2f max %.2f: %s'%(f,na,nu,T.mean(),T.max(),' '.join('%s %.2f'%(k,v.mean()) for k,v in L.items() if v.max()>0)))
print('\n'.join(o))
