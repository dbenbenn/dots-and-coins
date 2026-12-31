"""ts.py r s f na nu ns : loss terms of a pair at small distances with ns sub-bands"""
import sys; sys.path[:0]=['exact','box','.']; from pair import *; LIB.settol(d(1e-3))
r,s,f=map(float,sys.argv[1:4]); na,nu,ns=map(int,sys.argv[4:7]); M,L=bound(cell(r,f*h0(r)),cell(s,f*h0(s)),nu,na,8,ns=ns,K=(1,1),P=8,DM=6); T=sum(L.values()); print('(%g, %g) f %g na %d nu %d ns %d: mean %.2f max %.2f'%(r,s,f,na,nu,ns,T.mean(),T.max()),' '.join('%s %.2f'%(k,v.mean()) for k,v in L.items() if v.max()>0))
