"""feats4.py: signed Fourier features of the digit strings (main part, tile losses, distance losses, BETW: angles between grid multiples). exec with g, nf, SUB, BETW, D_, P, q12, RS defined"""
BETW=1
K1=[np.array([[2*q[3],2*q[3]+q[4]],[2*q[3]+q[4],2*(q[3]+q[4]+q[5])]]) for q in q12]; Kq=[np.linalg.eigh(k) for k in K1]; Ka=[np.linalg.eigh(abs(k)) for k in K1]
SUB=1
def feats(I,u0,u1,na,ns,frac):
    """signed Fourier features of the strings of the distances g[I] (consecutive) for one direction bin: main part and losses"""
    J=np.arange(max(I[0]-1,0),min(I[-1]+2,nf)); n=len(J); gn=np.r_[g[J][1:],g[J][-1]]; R=np.ascontiguousarray(np.r_[g[J],g[J]+(gn-g[J])/(2*SUB),g[J]+(gn-g[J])/SUB]); nb=12*ns; buf=np.zeros((3*n,nb+1,na),f32); D_.digits(3*n,P(R),ctypes.c_double(u0),ctypes.c_double(u1),na,nb,ctypes.c_double(1/36/ns),4,P(buf)); hx=1/np.cos((u0+u1)/2)**2
    B=torch.from_numpy(buf); N=B[:,1:]; X=torch.stack([(B[:,:1]-N).clamp(min=0),N],1); a=X[:n]; e=(X[n:2*n-1]-(a[:-1]+X[2*n:3*n-1])/2).contiguous().numpy(); dl=np.zeros_like(e); rs=np.zeros_like(e); RS.reset2(ctypes.c_long(e.size//na),na,P(e),P(dl),P(rs))
    def up(A): A=torch.from_numpy(A); z=torch.zeros_like(A[:1]); return torch.maximum(torch.cat([z,A]),torch.cat([A,z]))
    k=I-J[0]; dl=up(dl)[k]; rs=up(rs)[k]; a=a[k]; w=(a*(1-a)).clamp(min=0).sqrt(); m=((a>1e-6)&(a<1-1e-6)).float(); w3=m*a.clamp(1e-9,1)**.75*(1-a).clamp(1e-9,1)**.25; gr=torch.maximum((a.roll(-1,3)-a).abs(),(a.roll(1,3)-a).abs()); va=(a*(1-a)).clamp(min=0); F=[]; S=[]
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
                    for p,r in ((gr,dl),(a,rs))+(((gr,va),) if BETW else ()): x,y=mix(p)/2,mix(r)*2; F+=[(x+y)/2**.5,(x-y)/2**.5]; S+=[s,-s]
    for l in range(nb):
        W=np.pi*np.clip((hx-1-l/36/ns)*36*ns,0,1)/36/ns*1e4*frac; k=K1[l//ns]
        if W<=0: continue
        F.append(float(np.sqrt(W*abs(k[1,1])))*w[:,1,l]); S.append(1.)
        if k[0,0]>1e-7:
            ev,V=np.linalg.eigh(np.array([[k[0,0],k[0,1]],[k[0,1],0.]]))
            for q in range(2): F.append(float(np.sqrt(W*abs(ev[q])))*(float(V[0,q])*w3[:,0,l]+float(V[1,q])*w3[:,1,l])); S.append(np.sign(ev[q]))
    f=torch.fft.rfft(torch.stack(F,1),dim=2)/na; return torch.cat([f.real,f.imag],1).permute(2,0,1).contiguous(),torch.tensor(np.r_[S,S],dtype=torch.float32)
