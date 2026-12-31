"""pair.py: strings of ends.cpp and the bound for a pair of distance cells. Loss terms by name; optional outward rounding to Q bits."""
import sys,os; sys.path[:0]=['box','.','exact']; import numpy as np,torch,ctypes
from concurrent.futures import ThreadPoolExecutor; POOL=ThreadPoolExecutor(int(os.environ.get('TH','3'))); torch.set_num_threads(1)
LIB=ctypes.CDLL('./exact/%s.so'%os.environ.get('LIBR','ends')); d=ctypes.c_double; f32=np.float32; P_=lambda a:a.ctypes.data_as(ctypes.c_void_p); NAMES=['m0','m1','dl','rs','w2','up','gr','nn','lo']
q12=np.load('q15.npz')['q'].reshape(-1,6)[-12:]; KM=np.array([[[2*z[3],2*z[3]+z[4]],[2*z[3]+z[4],2*(z[3]+z[4]+z[5])]] for z in q12])          # band, D/N, D/N
h0=lambda r:max(2e-4,.0216*r) if r<.3 else min(.0054*r,.016)
KK=np.array(sorted({abs((i*i+i*j+j*j)**.5*2+e) for i in range(30) for j in range(30) for e in (-2,0,2)}))
def cell(x,h):
    a,b=max(x-h/2,1e-5),x+h/2
    for z in KK[(KK<10.2)&(KK>a)&(KK<b)]:
        if z<=x: a=max(a,z)
        else: b=min(b,z)
    return a,b
def strings(c,u0,u1,na,K=(4,2),P=4,SF=1.3,DM=3,ns=1):
    nb=12*ns; out=np.zeros((9,2*nb,na),f32); wt=np.zeros(nb); info=np.zeros(2); LIB.ends(d(c[0]),d(c[1]),d(u0),d(u1),na,nb,d(1/36/ns),K[0],K[1],P,DM,d(SF),P_(out),P_(wt),P_(info)); X=dict(zip(NAMES,torch.from_numpy(out).view(9,2,nb,na)))
    w2=X.pop('w2'); lo,up=X['lo'],X['up']; X['w']=(w2*(1-w2)).clamp(min=0).sqrt(); t=torch.where(lo>.75,lo,torch.clamp(up,max=.75)); t=torch.where((up<1e-9)|(lo>1-1e-9),t*0,t); X['w3']=(t.clamp(1e-9,1)**.75*(1-t).clamp(1e-9,1)**.25)*(t>0); X['gr0']=torch.maximum(*[torch.maximum((X[m].roll(-1,2)-X[m]).abs(),(X[m].roll(1,2)-X[m]).abs()) for m in ('m0','m1')])
    nn=X['nn']; X['nn']=torch.where(nn<1,nn,nn**2).sqrt(); n2=nn+nn.roll(-1,2); X['nn2']=torch.where(n2<1,n2,n2**2).sqrt(); X['info']=info; X['va']=X['w']**2; return X,wt
def cw(lo,up):          # sup of sqrt(a(1-a)) and a^3/4 (1-a)^1/4 for a in [lo, up]
    a=torch.where(lo>.5,lo,up.clamp(max=.5)); w=(a*(1-a)).clamp(min=0).sqrt(); t=torch.where(lo>.75,lo,up.clamp(max=.75)); t=torch.where((up<1e-9)|(lo>1-1e-9),t*0,t); return w,(t.clamp(1e-9,1)**.75*(1-t).clamp(1e-9,1)**.25)*(t>0)
def strings2(c,u0,u1,na,**kw):
    """strings of the partner that is turned by angles between the grid multiples: covariance factors as suprema over all shifts of the tile, from digits of quarter tiles"""
    X,wt=strings(c,u0,u1,na,**kw); Z,_=strings(c,u0,u1,4*na,**kw); lo,up=Z['lo'],Z['up']; w=X['w']*0; w3=w.clone(); v4=cw(lo,up)[0]**2; sl=lambda v,j:sum(v.roll(-j-t,2) for t in range(4))/4
    for j in range(4):
        a,b=sl(lo,j),sl(lo,j+1); m,M=sl(up,j),sl(up,j+1); d_=(v4.roll(-j,2)+v4.roll(-j-4,2))/4          # quarter tiles that leave and enter: each deviates from its chord by at most a(1-a)/4 (gap 2 in ../lean/RESUME.md)
        l,h=(torch.minimum(a,b)-d_).clamp(min=0),(torch.maximum(m,M)+d_).clamp(max=1); h=torch.where(torch.maximum(m,M)<1e-9,h*0,h); l=torch.where(torch.minimum(a,b)>1-1e-9,l*0+1,l); x,y=cw(l[...,::4],h[...,::4]); w=torch.maximum(w,x); w3=torch.maximum(w3,y)
    X['w'],X['w3']=w,w3; return X,wt
def corr(x,y): return torch.fft.irfft(torch.fft.rfft(x.double()).conj()*torch.fft.rfft(y.double()),n=x.shape[-1])/x.shape[-1]          # mean over i of x_i y_(i+k)
TERMS=dict(cov=(('w','w'),),dist=(('dl','gr0'),('gr','dl')),rest=(('rs','up'),('up','rs')),angle=(('gr','va'),))
KF=KM*0; KF[:,1,1]=np.minimum(KM[:,1,1],0)          # far pairs: D D' and D N' >= 0 dropped, only the negative N N' terms
def bound(cr,cs,nu,na,q=None,far=False,ns=1,**kw):
    """main part at the 4 corners [2,2,na] and losses {term: [na]}, symmetrized in the angle"""
    M=torch.zeros(2,2,na).double(); L={t:torch.zeros(na).double() for t in list(TERMS)+['round']}; fl=lambda z:(z+z.flip(-1).roll(1,-1))/2
    ST=list(POOL.map(lambda z:z[2](z[0],np.pi/6*z[1]/nu,np.pi/6*(z[1]+1)/nu,na,ns=ns,**kw),[(c,b,g) for b in range(nu) for c,g in ((cr,strings),(cs,strings2))][::-1]))[::-1]          # last bins are the slowest: first
    for b in range(nu):
        (X,wt),(Y,_)=ST[2*b],ST[2*b+1]; W=np.pi*wt/36/ns*1e4/nu; S=2.**(q or 0)
        if q:
            for Z in (X,Y):
                for n_ in ('m0','m1'): Z[n_]=(torch.round(torch.cumsum(Z[n_].double(),2)*S)/S).diff(dim=2,prepend=torch.zeros(2,12*ns,1).double()).float()          # rounding of the cumulative sums: a distance error of at most half a unit
                Z['dl']=Z['dl']+.5/S          # everywhere: the rounding of the cumulative sums also lasts along runs of equal digits (gap 3)
                for n_ in ('w','w3','gr','up','dl','rs','va'): z=Z[n_]; Z[n_]=torch.where(z>1e-7,(z*S-1e-4).ceil()/S,z*0)
                Z['gr0']=torch.maximum(*[torch.maximum((Z[m].roll(-1,2)-Z[m]).abs(),(Z[m].roll(1,2)-Z[m]).abs()) for m in ('m0','m1')])
        for i in range(2):
            for j in range(2):
                c=W*np.repeat((KF if far else KM)[:,i,j],ns); sel=np.where(abs(c)>1e-9)[0]
                if not len(sel): continue
                c=torch.tensor(c[sel])[:,None]; x={a:v[i][sel] for a,v in X.items() if a!='info'}; y={a:v[j][sel] for a,v in Y.items() if a!='info'}
                for p in range(2):
                    for r in range(2): M[p,r]-=(c*corr(x['m%d'%p],y['m%d'%r])).sum(0)
                for t,l in TERMS.items():
                    for u,v in l:
                        if u=='w' and (i,j)!=(1,1): u=v='w3'
                        e=corr(x[u],y[v]); L[t]+=(c.abs()*e).sum(0)
    L['cov']=torch.maximum(L['cov'],L['cov'].roll(1,-1))          # C[k] covers the angles from k to k+1: as a node value max(C[k-1], C[k]) (gap 1)
    return fl(M),{t:fl(v) for t,v in L.items()}
