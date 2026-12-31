"""cmp_simple.py : losses of the pair bound (far, N N' only) with units.cpp and with the simple rule (usimple.cpp), quarter tiles (K=4) or whole tiles (K=1) for the turned partner, digit ranges from the decomposition (DEC), tangent lines for sqrt (TAN)"""
import sys,os; os.environ['LIBR']=os.environ.get('LIBR','units'); sys.path[:0]=['exact','box','.']; import pair; from pair import *; import ctypes
LU=pair.LIB; LS=ctypes.CDLL('./exact/int/usimple.so'); LU.settol(d(1e-3)); LS.settol(d(float(os.environ.get('TOL','1e-3'))))
S0,S2=pair.strings,pair.strings2; TC=[2.**-k for k in range(1,14,2)]
def cwt(lo,up): # sup of sqrt(a(1-a)) through tangent lines of the concave function at a = c, 1-c
    f=lambda c:(c*(1-c))**.5; g=lambda c:(1-2*c)/(2*f(c)); w=lo*0+.5
    for c in TC:
        for c_ in (c,1-c): L=lambda a:f(c_)+g(c_)*(a-c_); w=torch.minimum(w,torch.maximum(L(lo),L(up)))
    return torch.where((up<=0)|(lo>=1),w*0,w.clamp(min=0))
def rngs(X):
    D=X['dl']+X['dl'].roll(1,2)+X['rs']; return (torch.minimum(X['m0'],X['m1'])-D).clamp(min=0),(torch.maximum(X['m0'],X['m1'])+D).clamp(max=1)
def new1(c,u0,u1,na,**kw):
    X,wt=S0(c,u0,u1,na,**kw)
    if DEC:
        lo,up=rngs(X); X['up']=up; X['va']=torch.where((lo<=.5)&(up>=.5),lo*0+.25,torch.maximum(lo*(1-lo),up*(1-up))); w=cwt(lo,up); X['w']=w if TAN else X['va'].sqrt(); D=X['dl']+X['dl'].roll(1,2)+X['rs']
        dD=D+D.roll(-1,2); a,b=[X[m].roll(-1,2)-X[m] for m in ('m0','m1')]; g=torch.maximum(a.abs(),b.abs())+X['dl']*2+X['dl'].roll(1,2)+X['dl'].roll(-1,2)+X['rs']+X['rs'].roll(-1,2); X['gr']=torch.maximum(g,g.roll(1,2)).clamp(max=1); X['_lo']=lo
    return X,wt
def new2(c,u0,u1,na,**kw):
    if K4: return S2(c,u0,u1,na,**kw)
    X,wt=new1(c,u0,u1,na,**kw); lo,up=rngs(X); va=X['va'] if DEC else torch.where((lo<=.5)&(up>=.5),lo*0+.25,torch.maximum(lo*(1-lo),up*(1-up)))
    # tile turned by g: (1-g) a_i + g a_(i+1) + eps, |eps| <= v_i + v_(i+1)
    v=va+va.roll(-1,2); l=(torch.minimum(lo,lo.roll(-1,2))-v).clamp(min=0); h=(torch.maximum(up,up.roll(-1,2))+v).clamp(max=1); X['w']=cwt(l,h) if TAN else torch.where((l<=.5)&(h>=.5),l*0+.5,torch.maximum(l*(1-l),h*(1-h)).sqrt()); return X,wt
pair.strings,pair.strings2=new1,new2
for l in open(sys.argv[1]):
    w=l.split()
    if len(w)<8 or w[5]=='none': continue
    r,s=float(w[2]),float(w[3]); p=[float(x) for x in w[5].split(',')]; p+=[1]*(4-len(p)); f,na,nu,ns=p[0],int(p[1]),int(p[2]),int(p[3])
    if max(r,s)<=4 or min(r,s)<float(os.environ.get('MINS','2')): continue
    print('%.2f %.2f %g,%d,%d budget %s'%(r,s,f,na,nu,w[6]))
    for nm,lib,K4,DEC,TAN,P,DM in (('units  ',LU,1,0,0,8,6),('units DM3',LU,1,0,0,8,3),('simple ',LS,1,0,0,8,6),('sim K1 DEC',LS,0,1,0,8,6),('sim K1 DEC TAN',LS,0,1,1,8,6),('  same DM3',LS,0,1,1,8,3)):
        pair.LIB=lib; M,L=bound(cell(r,f*h0(r)),cell(s,f*h0(s)),nu,na,8,far=True,ns=ns,K=(1,1),P=P,DM=DM); print('   %-15s'%nm,' '.join('%s %.2f'%(k,v.mean()) for k,v in L.items() if v.max()>0),'total %.2f  main %.3f'%(sum(L.values()).mean(),M.mean()))
