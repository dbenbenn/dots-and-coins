"""test_rule.py r,f,na,nu KS DMX : strings of rule.cpp against ideal.cpp. True chord strings differ by at most dl resp. rs; counts and losses by kind (end, gap, crude) per string"""
import sys,os; os.environ['LIBR']='units'; sys.path[:0]=['exact','box','.']; import pair; from pair import *
LI=ctypes.CDLL('./exact/int/ideal.so'); LC=ctypes.CDLL('./exact/int/rule.so'); buf=np.zeros(8); lb=np.zeros(32)
r,f,na,nu=sys.argv[1].split(','); r,f,na,nu=float(r),float(f),int(na),int(nu); LC.settg(int(os.environ.get('TG','1'))); LC.setks(int(sys.argv[2]),int(sys.argv[3]),d(0)); c=cell(r,f*h0(r))
for b in range(nu):
    g=lambda L:(setattr(pair,'LIB',L),strings(c,np.pi/6*b/nu,np.pi/6*(b+1)/nu,na,K=(1,1),P=8,DM=5))[1]; Y,wi=g(LI); LC.cnt(P_(buf)); LC.settest(0,P_(lb)); X,wt=g(LC); LC.cnt(P_(buf)); LC.settest(0,P_(lb))
    k=np.where(wt>.02)[0]; x={m:v[1][k].double() for m,v in X.items() if m!='info'}; y={m:v[1][k].double() for m,v in Y.items() if m!='info'}; nk=2*len(np.where(wt>0)[0])
    # cumulative difference of the node strings, against dl of both; whole turn against rs
    bad=0
    for m in ('m0','m1'):
        e=(x[m]-y[m]); cs=e.cumsum(1); w=x['dl']+y['dl']; # exists constant z with |cs - z| <= w + accumulated rs is not implied; compare digits: |digit diff| <= dl_i+dl_(i-1)+rs_i of both
        t=w+w.roll(1,1)+x['rs']+y['rs']; bad=max(bad,float((e.abs()-t).max()))
    print(sys.argv[1:],'bin',b,'strings',len(k),'max digit diff %.3f excess %.4f'%((x['m0']-y['m0']).abs().max(),bad),'| dl %.2f ideal %.2f | rs %.3f ideal %.3f'%(x['dl'].sum(1).mean(),y['dl'].sum(1).mean(),x['rs'].sum(1).mean(),y['rs'].sum(1).mean()),'| units per string',(buf[:4]/nk).round(1),'loss',(lb[24:28]/nk).round(2))
    br=np.zeros(16); LC.brk(P_(br)); print('     dl of ends: del,zz,xx+yy,xy,xz+yz,k,et,chi',(br[:8]/nk).round(2),' rs: del,zz,et p,et xx,k xz',(br[8:13]/nk).round(2)); sys.stdout.flush()
