"""t2.py r s f na nu : loss terms of one pair, by precision of the strings"""
import sys; sys.path[:0]=['exact','box','.']; from pair import *; import time
r,s,f=map(float,sys.argv[1:4]); na,nu=map(int,sys.argv[4:6]); cr,cs=cell(r,f*h0(r)),cell(s,f*h0(s)); o=['(%g, %g) f %g na %d nu %d'%(r,s,f,na,nu)]; MD={}
for nm,q,kw in (('truth',None,dict(K=(4,2),P=16,DM=2,SF=0.)),('mid',None,dict(K=(4,2),P=8,DM=4)),('low',None,dict(K=(2,1),P=4,DM=4)),('low8',8,dict(K=(2,1),P=4,DM=4)),('low6',6,dict(K=(2,1),P=4,DM=4))):
    t=time.time(); M,L=bound(cr,cs,nu,na,q,**kw); T=sum(L.values()); MD[nm]=M; o.append('  %-6s mean loss %.2f (max %.2f): %s; main shift %.3f; %.1fs'%(nm,T.mean(),T.max(),' '.join('%s %.2f'%(k,v.mean()) for k,v in L.items() if v.max()>0),(M-MD['truth']).abs().max(),time.time()-t))
print('\n'.join(o),flush=True)
