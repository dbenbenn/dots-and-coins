"""repair.py : what the repairs of claims.py cost: mean over the angle of the losses of a pair before and after (units of the pair term); (r, s, setting, mode)"""
import os,sys; assert 'box' not in os.environ['CACHE']; sys.path[:0]=['box/tab']; import numpy as np; from gram2 import *
def patch(Z,what):
    m=np.array(Z.m).astype(np.int64); r=lambda x,j:np.roll(x,-j,-1); ec=m[:,:,12]; d1=abs(r(ec,1)-ec); d2=abs(r(ec,2)-2*r(ec,1)+ec)
    if 'g' in what: st=np.maximum(abs(r(m[:,:,0],1)-m[:,:,0]),abs(r(m[:,:,1],1)-m[:,:,1])); m[:,:,3]=st+np.maximum(d2,r(d2,-1))
    if 'u' in what: m[:,:,6]=np.maximum(abs(m[:,:,0]),abs(m[:,:,1]))+np.maximum(d1,r(d1,-1))
    if 'e' in what: q=2.**Z.Q; m[:,:,11]=np.where(m[:,:,11]>0,np.ceil(np.sqrt((m[:,:,11]/q)**2+1/64)*q),0)
    Y=object.__new__(Strings); Y.__dict__.update(Z.__dict__); Y.m=m.astype(np.int16); return Y
for r,s,(f,na,nu,ns),mo in [(9.32,4.14,(1,1024,16,1),'F'),(3.46,2,(.5,1024,32,2),'P'),(2,2,(.5,1024,32,2),'P'),(4.1,3.5,(.5,1024,32,2),'P'),(3.9,.12,(.5,1024,32,2),'A'),(.1,.05,(.5,256,64,3),'A'),(1.2,.6,(.5,1024,32,2),'Q')]:
    Z=Strings([cell(x,f*h0(x)) for x in (r,s)],na,nu,ns,0,P=8,DM=5); o=[]
    for w in ('','g','u','e','gue'):
        m,e,L=Z.bound([0],patch(Z,w),[1],parts=True,mode=mo); o.append(sum(float(v.mean()) for v in L.values()))
    print((r,s),(f,na,nu,ns),mo,'losses %.3f; second difference on both ends +%.4f, up +%.4f, variance (upper estimate) +%.4f; all +%.4f'%(o[0],*[x-o[0] for x in o[1:]]),flush=True)
