"""t3.py r s f na nu : error sources, by subdivision and tolerance"""
import sys; sys.path[:0]=['exact','box','.']; from pair import *; import time
r,s,f=map(float,sys.argv[1:4]); na,nu=map(int,sys.argv[4:6]); cr,cs=cell(r,f*h0(r)),cell(s,f*h0(s)); o=['(%g, %g) f %g na %d nu %d'%(r,s,f,na,nu)]
for K,P,DM,tol in (((1,1),4,6,1e-3),((1,1),8,6,1e-3),((1,1),8,8,1e-4)):
    a=[]; LIB.settol(d(tol)); t=time.time(); X,_=strings(cr,np.pi/6*(nu-2)/nu,np.pi/6*(nu-1)/nu,na,K=K,P=P,DM=DM); t=time.time()-t
    for m in (0,31): LIB.setmask(m); M,L=bound(cr,cs,nu,na,None,K=K,P=P,DM=DM); a.append('%d: %.3f + cov %.2f angle %.2f'%(m,(L['dist']+L['rest']).mean(),L['cov'].mean(),L['angle'].mean()))
    if K==(1,1) and DM==6:
        for m in (1,2,8,16): LIB.setmask(m); M,L=bound(cr,cs,nu,na,None,K=K,P=P,DM=DM); a.append('%d: %.3f'%(m,(L['dist']+L['rest']).mean()))
    LIB.setmask(31); o.append('  K %s P %d DM %d tol %g (one bin %.0f ms, %d ends): '%(K,P,DM,tol,t*1e3,X['info'][0])+', '.join(a))
print('\n'.join(o))
