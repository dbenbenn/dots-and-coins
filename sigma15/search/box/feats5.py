"""feats5.py: like feats4, for one distance cell with the losses maximized over the cell"""
BETW=1; NT_=5; SLACK=float(os.environ.get('SLACK','1')); RS3=ctypes.CDLL("./box/reset3.so")
K1=[np.array([[2*q[3],2*q[3]+q[4]],[2*q[3]+q[4],2*(q[3]+q[4]+q[5])]]) for q in q12]; Kq=[np.linalg.eigh(k) for k in K1]; Ka=[np.linalg.eigh(abs(k)) for k in K1]
SUB=1
def feats(cell,u0,u1,na,ns,frac):
    """cell = (lo, r, hi): strings at the node r; losses = maxima over NT_ distances of the whole cell [lo, hi] around it (both halves: errors against the interpolation between lo and hi)"""
    lo,r0,hi=cell; T=NT_; ts=np.linspace(0,1,T+2); R=np.ascontiguousarray(np.r_[r0,lo+(hi-lo)*ts]); nb=12*ns; buf=np.zeros((T+3,nb+1,na),f32); D_.digits(T+3,P(R),ctypes.c_double(u0),ctypes.c_double(u1),na,nb,ctypes.c_double(1/36/ns),4,P(buf)); hx=1/np.cos((u0+u1)/2)**2
    B=torch.from_numpy(buf); N=B[:,1:]; X=torch.stack([(B[:,:1]-N).clamp(min=0),N],1); a=X[:1]; C=X[1:]; t_=torch.tensor(ts[1:-1]).float()[:,None,None,None]; e=(C[1:-1]-((1-t_)*C[:1]+t_*C[-1:])).contiguous().numpy(); m=e[0].size//na; dl=np.zeros((1,)+e.shape[1:],f32); rs=np.zeros_like(dl); RS3.reset3(ctypes.c_long(m),T,na,P(e),P(dl),P(rs)); dl=SLACK*torch.from_numpy(dl); rs=SLACK*torch.from_numpy(rs)
    mx=lambda g:g(C).max(0,keepdim=True).values
    w=mx(lambda a:(a*(1-a)).clamp(min=0).sqrt()); w3=mx(lambda a:((a>1e-6)&(a<1-1e-6)).float()*a.clamp(1e-9,1)**.75*(1-a).clamp(1e-9,1)**.25); gr=mx(lambda a:torch.maximum((a.roll(-1,3)-a).abs(),(a.roll(1,3)-a).abs())); va=mx(lambda a:(a*(1-a)).clamp(min=0)); up_=mx(lambda a:a); F=[]; S=[]
    for l in range(nb):
        W=np.pi*np.clip((hx-1-l/36/ns)*36*ns,0,1)/36/ns*1e4*frac
        if W<=0: continue
        for (ev,V),main in ((Kq[l//ns],1),(Ka[l//ns],0)):
            for q in range(2):
                if abs(ev[q])<1e-7: continue
                c=np.sqrt(W*abs(ev[q])); mix=lambda A:float(c*V[0,q])*A[:,0,l]+float(c*V[1,q])*A[:,1,l]; s=np.sign(ev[q])
                if main: F.append(mix(a)); S.append(-s)
                else:
                    pass
                    for p,r in ((gr,dl),(up_,rs))+(((gr,va),) if BETW else ()): x,y=mix(p)/2,mix(r)*2; F+=[(x+y)/2**.5,(x-y)/2**.5]; S+=[s,-s]
    for l in range(nb):
        W=np.pi*np.clip((hx-1-l/36/ns)*36*ns,0,1)/36/ns*1e4*frac; k=K1[l//ns]
        if W<=0: continue
        F.append(float(np.sqrt(W*abs(k[1,1])))*w[:,1,l]); S.append(1.)
        if k[0,0]>1e-7:
            ev,V=np.linalg.eigh(np.array([[k[0,0],k[0,1]],[k[0,1],0.]]))
            for q in range(2): F.append(float(np.sqrt(W*abs(ev[q])))*(float(V[0,q])*w3[:,0,l]+float(V[1,q])*w3[:,1,l])); S.append(np.sign(ev[q]))
    f=torch.fft.rfft(torch.stack(F,1),dim=2)/na; return torch.cat([f.real,f.imag],1).permute(2,0,1).contiguous(),torch.tensor(np.r_[S,S],dtype=torch.float32)
