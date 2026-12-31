"""test_closed.py r,f,na,nu ... : closed.cpp against ideal.cpp, and each unit of closed.cpp against its converged tails (kinds: end, gap, tangent arc, uncertain lens of a tangent arc)"""
import sys,os; os.environ['LIBR']='units'; sys.path[:0]=['exact','box','.']; import pair; from pair import *
LI=ctypes.CDLL('./exact/int/ideal.so'); LC=ctypes.CDLL('./exact/int/closed.so'); buf=np.zeros(32)
for a in sys.argv[1:]:
    r,f,na,nu=a.split(','); r,f,na,nu=float(r),float(f),int(na),int(nu); c=cell(r,f*h0(r)); LC.settest(1,None)
    for b in range(nu):
        g=lambda L:(setattr(pair,'LIB',L),strings(c,np.pi/6*b/nu,np.pi/6*(b+1)/nu,na,K=(1,1),P=8,DM=5))[1]; Y,wi=g(LI); X,wt=g(LC)
        k=np.where(wt[2:]>.02)[0]+2
        if len(k)==0: continue
        x={m:v[1][k] for m,v in X.items() if m!='info'}; y={m:v[1][k] for m,v in Y.items() if m!='info'}; LC.settest(1,P_(buf)); L=buf[24:28]/24
        print(a,'bin',b,'strings',len(k),'max digit diff %.3f'%(x['m0']-y['m0']).abs().max(),'| dl closed %.2f ideal %.2f | rs closed %.3f ideal %.3f | ends %.0f tangent %.1f vertex %.1f'%(x['dl'].sum(1).mean(),y['dl'].sum(1).mean(),x['rs'].sum(1).mean(),y['rs'].sum(1).mean(),X['info'][0]/24,X['info'][1]/24,(X['info'][1]*1e3%1)*1e3/12),'| units: worst',' '.join('%.3f'%v for v in buf[:4]),'bad',buf[8:12].astype(int),'of',buf[16:20].astype(int),'loss by kind',(buf[24:28]/24/len(k)).round(2))
