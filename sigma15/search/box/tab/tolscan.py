"""tolscan.py r s f na nu ns far TOLX TOLY : loss and time of pair.bound when the splitting tolerance of the strings is TOLX (whole tiles) and TOLY (quarter tiles)"""
import os,sys,time; sys.path[:0]=['exact','box','.']; os.environ.setdefault('LIBR','units'); os.environ.setdefault('TH','2'); import pair; from pair import *
a=sys.argv[1:]; r,s,f=map(float,a[:3]); na,nu,ns,far=map(int,a[3:7]); tx,ty=map(float,a[7:9]); LIB.setmask(31); tot=[0.,0.]; tm=[0.,0.]; o=pair.strings
def g(c,u0,u1,n,**k):
    q=int(n!=na); LIB.settol(d([tx,ty][q])); t=time.time(); z=o(c,u0,u1,n,**k); tm[q]+=time.time()-t; return z
pair.strings=g; pair.POOL=type('S',(),{'map':staticmethod(lambda h,l:[h(x) for x in l])})   # one thread: settol is per thread or global
M,L=pair.bound(cell(r,f*h0(r)),cell(s,f*h0(s)),nu,na,8,far=bool(far),ns=ns,K=(1,1),P=4,DM=int(os.environ.get('DM','6'))); T=sum(L.values())
print(a,'loss mean %.3f max %.3f |'%(T.mean(),T.max()),' '.join('%s %.3f'%(k,v.mean()) for k,v in L.items()),'| time whole %.1f quarter %.1f'%tuple(tm),flush=True)
