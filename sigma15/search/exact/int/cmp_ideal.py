"""cmp_ideal.py : strings of ideal.cpp against units.cpp (deep splitting): node digits, sums of dl and rs, units per string"""
import sys,os; os.environ['LIBR']='units'; sys.path[:0]=['exact','box','.']; import pair; from pair import *
LU=pair.LIB; LI=ctypes.CDLL('./exact/int/ideal.so'); LU.settol(d(1e-3))
for a in sys.argv[1:]:
    r,f,na,nu=a.split(','); r,f,na,nu=float(r),float(f),int(na),int(nu); c=cell(r,f*h0(r))
    for b in range(nu):
        pair.LIB=LU; X,wt=strings(c,np.pi/6*b/nu,np.pi/6*(b+1)/nu,na,K=(1,1),P=8,DM=5); pair.LIB=LI; Y,wi=strings(c,np.pi/6*b/nu,np.pi/6*(b+1)/nu,na,K=(1,1),P=8,DM=5)
        k=np.where(wt[2:]>.02)[0]+2; x={m:v[1][k] for m,v in X.items() if m!='info'}; y={m:v[1][k] for m,v in Y.items() if m!='info'}
        if len(k)==0: continue
        print(a,'bin',b,'strings',len(k),'max digit diff %.3f'%(x['m0']-y['m0']).abs().max(),'mean diff %.1e'%(x['m0']-y['m0']).mean(1).abs().max(),'| dl units %.2f ideal %.2f | rs units %.3f ideal %.3f | min digit %.3f max %.3f | ends/string %.0f tangent %.1f vertex %.1f'%(x['dl'].sum(1).mean(),y['dl'].sum(1).mean(),x['rs'].sum(1).mean(),y['rs'].sum(1).mean(),y['m0'].min(),y['m0'].max(),Y['info'][0]/24,int(Y['info'][1])/24,(Y['info'][1]%1)*1e6/12))
