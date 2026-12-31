"""ckloss.py r,s,budget f,na,nu ... : loss of the pair bound (far, N N' only) when the full bands take the strings of ck.py (env UNITS = names of the variant in ckpair.region), the cut bands those of ideal.cpp"""
import sys,os; A=sys.argv[1:]; sys.argv=['x','/dev/null']; exec(open('exact/int/cmp_simple.py').read()); import time; sys.path[:0]=['exact/int']; import ck,ckpair
from concurrent.futures import ProcessPoolExecutor
K4,DEC,TAN=0,1,1; pair.LIB=ctypes.CDLL('./exact/int/ideal.so'); r,s,BU=map(float,A[0].split(',')); SG=S0; PX=int(os.environ.get('PX','0')); import ckpiece,ck2; ONLY=os.environ.get('CK','1')=='1'
def one(a):
    c,b,nu,l,n=a; u0,u1=ck.NA//12*b//nu,ck.NA//12*(b+1)//nu; uc,uh=(u0+u1)//2,(u1-u0)//2; St=ckpiece.region(ck.Box(uc,uh,1+l/36,1+(l+1)/36),ck.Cell(*c),n,PX,uc,uh,1+l/36,1+(l+1)/36) if PX>0 else ck2.region(ck.Box(uc,uh,1+l/36,1+(l+1)/36),ck.Cell(*c),n) if PX<0 else ckpair.region(ck.Box((u0+u1)//2,(u1-u0)//2,1+l/36,1+(l+1)/36),ck.Cell(*c),n); T=St.T; return [np.array(v)/T for v in (St.m0,St.m1,St.dl,St.rs)]+[[v/T for v in St.los],St.cnt]
if __name__=='__main__':
    PO=ProcessPoolExecutor(8)
    for a in A[1:]:
        f,na,nu=[float(x) if i==0 else int(x) for i,x in enumerate(a.split(','))]; t=time.time(); cs=[cell(x,f*h0(x)) for x in (r,s)]; RES={}
        if ONLY:
            J=[(c,b,nu,l,na) for c in cs for b in range(nu) for l in range(12) if (1+(l+1)/36)*np.cos(np.pi/6*b/nu)**2<=1]; RES=dict(zip(J,PO.map(one,J)))
        def strings(c,u0,u1,n,**kw):
            X,wt=SG(c,u0,u1,n,**kw); b=round(u0/(np.pi/6/nu))
            for l in range(12):
                v=RES.get((c,b,nu,l,n))
                if v:
                    for nm,x in zip(('m0','m1','dl','rs'),v): X[nm][1][l]=torch.tensor(x).float()
                    sp=X['dl'][1][l]+X['dl'][1][l].roll(1,-1)+X['rs'][1][l]; X['up'][1][l]=torch.minimum(torch.ones(n),torch.maximum(X['m0'][1][l],X['m1'][1][l])+sp); X['lo'][1][l]=(torch.minimum(X['m0'][1][l],X['m1'][1][l])-sp).clamp(min=0)
            return X,wt
        S0=strings; M,L=bound(cs[0],cs[1],nu,na,8,far=True,ns=1,K=(1,1),P=8,DM=5)
        lo=np.array([v[4] for v in RES.values()]).mean(0) if RES else 0; cn=np.array([v[5] for v in RES.values()]).mean(0) if RES else 0
        print('%.2f %.2f budget %.2f | %-10s'%(r,s,BU,a),' '.join('%s %.2f'%(k,v.mean()) for k,v in L.items() if v.max()>0),'total %.2f'%sum(L.values()).mean(),'regions',len(RES),'units',cn,'loss in tiles',np.round(lo,2) if RES else '',' %.0f s'%(time.time()-t),flush=True)
