"""sound.py SEED SECS [Q ...] : end-to-end test of the pair bound on cells. Random pairs of distance cells (settings of box/samples), bound = bilinear main part of the 4 corners + losses (suprema over the cell), linear between grid angles;
compared with converged -v at random interior distances and angles. Then the same with every string rounded outward to Q bits. Prints violations and the added loss."""
import sys,os,time; sys.path[:0]=['box','.']; import numpy as np,torch; from fastv import gram; seed,SECS=int(sys.argv[1]),float(sys.argv[2]); QS=[int(x) for x in sys.argv[3:]] or [4,6,8]; th=int(os.environ.get('TH','2')); t0=time.time(); rng=np.random.default_rng(seed)
s=open('box/win.py').read(); A=s.index('import sys,os,time'); B=s.index('g=[];cl=[]'); sys.argv=['x','x']; G={}; exec(s[A:B],G); torch.set_num_threads(th)
D_,P_,q12=G['D_'],G['P'],G['q12']; import ctypes; RS=ctypes.CDLL('./box/reset3.so'); f32=np.float32; h0=lambda r:max(2e-4,.0216*r) if r<.3 else min(.0054*r,.016)
KK=np.array(sorted({abs((i*i+i*j+j*j)**.5*2+e) for i in range(30) for j in range(30) for e in (-2,0,2)}))
def cell(x,h):
    a,b=x-h/2,x+h/2; k=KK[(KK<10.2)&(KK>a)&(KK<b)]
    for z in k:
        if z<=x: a=max(a,z+1e-7)
        else: b=min(b,z-1e-7)
    return a,b
def strings(c,u0,u1,na,T=5):
    """[main lo, main hi, w, w3, gr, va, dl, up, rs] each [2 (D,N), 12 bands, na]"""
    a,b=c; ts=np.linspace(0,1,T+2); R=np.ascontiguousarray(a+(b-a)*ts); buf=np.zeros((T+2,13,na),f32); D_.digits(T+2,P_(R),ctypes.c_double(u0),ctypes.c_double(u1),na,12,ctypes.c_double(1/36),4,P_(buf)); X=torch.from_numpy(buf); N=X[:,1:]; C=torch.stack([(X[:,:1]-N).clamp(min=0),N],1)
    t_=torch.tensor(ts[1:-1]).float()[:,None,None,None]; e=(C[1:-1]-((1-t_)*C[:1]+t_*C[-1:])).contiguous().numpy(); m=e[0].size//na; dl=np.zeros(e.shape[1:],f32); rs=np.zeros_like(dl); RS.reset3(ctypes.c_long(m),T,na,P_(e),P_(dl),P_(rs)); mx=lambda g:g(C).max(0).values
    return dict(m0=C[0],m1=C[-1],w=mx(lambda a:(a*(1-a)).clamp(min=0).sqrt()),w3=mx(lambda a:((a>1e-6)&(a<1-1e-6)).float()*a.clamp(1e-9,1)**.75*(1-a).clamp(1e-9,1)**.25),gr=mx(lambda a:torch.maximum((a.roll(-1,2)-a).abs(),(a.roll(1,2)-a).abs())),va=mx(lambda a:(a*(1-a)).clamp(min=0)),up=mx(lambda a:a),dl=torch.from_numpy(dl),rs=torch.from_numpy(rs))
def corr(x,y): return torch.fft.irfft(torch.fft.rfft(x.double()).conj()*torch.fft.rfft(y.double()),n=x.shape[-1])/x.shape[-1]       # mean over i of x_i y_(i+k)
def bound(cr,cs,nu,na,q=None,w3on=True):
    """main at the 4 corners [2,2,na], losses [na] over all shifts, symmetrized"""
    M=torch.zeros(2,2,na).double(); Ls=torch.zeros(na).double()
    for b in range(nu):
        u0,u1=np.pi/6*b/nu,np.pi/6*(b+1)/nu; hx=1/np.cos((u0+u1)/2)**2; X,Y=strings(cr,u0,u1,na),strings(cs,u0,u1,na); W=torch.tensor([np.pi*np.clip((hx-1-l/36)*36,0,1)/36*1e4/nu for l in range(12)]).double(); k=torch.tensor(np.array([[[2*z[3],2*z[3]+z[4]],[2*z[3]+z[4],2*(z[3]+z[4]+z[5])]] for z in q12]))          # band, D/N, D/N
        if q:
            S=2.**q
            for Z in (X,Y):
                for n_ in ('m0','m1'): z=Z[n_]; r=(z*S).round()/S; Z[n_+'e']=(r-z).abs(); Z[n_]=r
                for n_ in ('w','w3','gr','va','up','dl','rs'): z=Z[n_]; Z[n_]=torch.where(z>1e-6,(z*S).ceil()/S,z*0)
                Z['ro']=torch.where(torch.maximum(Z['m0e'],Z['m1e'])>1e-7,torch.tensor(.5/S),torch.tensor(0.))
        for i in range(2):
            for j in range(2):
                c=W*k[:,i,j]; sel=(c.abs()>1e-9)
                if not sel.any(): continue
                c=c[sel][:,None]; x={a:v[i][sel] for a,v in X.items()}; y={a:v[j][sel] for a,v in Y.items()}
                for p in range(2):
                    for r in range(2): M[p,r]-=(c*corr(x['m%d'%p],y['m%d'%r])).sum(0)
                e=corr(x['dl'],y['gr'])+corr(x['gr'],y['dl'])+corr(x['rs'],y['up'])+corr(x['up'],y['rs'])+corr(x['gr'],y['va'])+corr(x['va'],y['gr'])
                e+=corr(x['w'],y['w']) if (i,j)==(1,1) else corr(x['w3'],y['w3'])
                if q: e+=corr(x['ro'],y['up'])+corr(x['up'],y['ro'])+2.**-q*corr(x['ro'],(y['ro']>0).float())
                Ls+=(c.abs()*e).sum(0)
    fl=lambda z:(z+z.flip(-1).roll(1,-1))/2; return fl(M),fl(Ls)
rows=[l.split() for l in open('box/samples/cost_sup.txt')]; rows=[(float(w[2]),float(w[3]),*[float(z) for z in w[5].split(',')]) for w in rows if len(w)>7 and w[5].count(',')==2]; H=[(2.004,2.004),(2.004,3.4681),(3.4681,3.4681),(4.004,2.004),(5.2955,3.4681),(14.01,14.01),(2.004,2.301),(1.4681,2.004)]
n=0; bad=0; worst=9; add={q:[] for q in QS}; lo=[]; tight=[]
while time.time()-t0<SECS:
    if n%3==0: r,s_=H[(n//3+seed)%len(H)]; f,na,nu=[(1,1024,16),(.5,2048,22)][rng.integers(2)]
    else: r,s_,f,na,nu=rows[rng.integers(len(rows))]
    na,nu=int(na),int(nu); 
    if na*nu>70000 or max(r,s_)<.3: n+=1; continue
    cr,cs=cell(r,f*h0(r)),cell(s_,f*h0(s_)); M,Ls=bound(cr,cs,nu,na); p=np.r_[0,1,rng.random(5)]; t=np.r_[0,1,rng.random(5)]; R=np.r_[cr[0]+(cr[1]-cr[0])*p,cs[0]+(cs[1]-cs[0])*t]; o=np.argsort(R); inv=np.argsort(o); C=gram(R[o],2048,max(64,2*nu),8192,3,4).numpy()
    k=np.arange(2048); th_=np.r_[rng.uniform(0,np.pi,300),np.minimum(np.pi,abs(rng.normal(0,.03,60))),np.pi/3*rng.integers(1,4,40)-abs(rng.normal(0,.01,40))]; cs_=np.cos(np.outer(th_,k)); x=th_/(2*np.pi)*na; i=np.floor(x).astype(int); g=x-i; at=lambda v:(1-g)*v.numpy()[i%na]+g*v.numpy()[(i+1)%na]
    for a in range(7):
        for b in range(7):
            if a+b and rng.random()<.6: continue
            tr=cs_@C[:,inv[a],inv[7+b]]; u=sum(((p[a] if P else 1-p[a])*(t[b] if Q else 1-t[b]))*at(M[P,Q]) for P in range(2) for Q in range(2))+at(Ls); d=(u-tr); lo.append(d.min()); bad+=int((d<-.03).sum()); 
            if d.min()<worst: worst=d.min(); wh=(r,s_,f,na,nu,p[a],t[b],th_[d.argmin()])
    tight.append(float(Ls.mean()))
    for q in QS: M2,L2=bound(cr,cs,nu,na,q); add[q].append((float((M2+L2-M-Ls).mean()),float((M2+L2-M-Ls).max())))
    n+=1
print('pairs of cells %d, comparisons %d; below the true value by more than .03: %d; least (bound - true) %.4f at'%(len(tight),len(lo)*400,bad,worst),tuple(np.round(wh,5)),'; median of least per point %.3f; mean loss %.2f'%(np.median(lo),np.mean(tight)))
for q in QS: a=np.array(add[q]); print('   digits of %d bits: added mean %.3f, median of max over angles %.3f, largest %.3f'%(q,a[:,0].mean(),np.median(a[:,1]),a[:,1].max()))
