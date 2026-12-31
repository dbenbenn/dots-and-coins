"""latt.py: losses at the corners (r, s, angle) of the worst sets (lattice triangles), by corner type: raise of T, tile loss, for several tile sizes"""
import sys; sys.path.insert(0,'box'); import numpy as np,torch,ctypes,itertools,collections; from fastv import D_,P,q12
z=np.load('q15.npz'); src=None; X=np.concatenate([np.load(f)['X'] for f in ('q15.npz','run_u15.npz','run_w15_3.npz')]); X=X[[3014,35,55,34,3221]] if len(X)>3300 else X[:5]
cnt=collections.Counter()
for x in X:
    for k in range(15):
        for i,j in itertools.combinations([a for a in range(15) if a!=k],2):
            u,v=x[i]-x[k],x[j]-x[k]; r,s=np.hypot(*u),np.hypot(*v); th=np.arccos(np.clip(u@v/r/s,-1,1)); r,s=sorted((round(r,2),round(s,2))); cnt[(r,s,round(th,2))]+=1/len(X)/455
D={k:torch.load(k,weights_only=False) for k in ('T40.pt','T61.pt')}; NS=D['T40.pt']['NS']; ZE={'T40.pt':np.arange(33)*32,'T61.pt':D['T61.pt']['ZE']}
def T(k,r,s,th):
    d=D[k]; f=lambda x:min(len(NS)-2,int(np.searchsorted(NS,x,'right')-1)); i,j=f(r),f(s); a=(r-NS[i])/(NS[i+1]-NS[i]); b=(s-NS[j])/(NS[j+1]-NS[j]); c=np.cos(th*np.arange(128)); q=lambda x,y:float(d['Q'][x,y].numpy()@c); return (1-a)*(1-b)*q(i,j)+a*(1-b)*q(i+1,j)+(1-a)*b*q(i,j+1)+a*b*q(i+1,j+1),float(d['Z'][i,j,int(np.searchsorted(ZE[k],min(th/np.pi*1024,1023.9),'right')-1)])
top=cnt.most_common(400); W=sum(cnt.values()); R0=np.array(sorted({x for (r,s,t),_ in top for x in (r,s)})); ex=lambda r:min((2*(i*i+i*j+j*j)**.5 for i in range(6) for j in range(6)),key=lambda l:abs(l-r)); R=np.ascontiguousarray([ex(r) if abs(ex(r)-r)<.012 else r for r in R0]); nr=len(R); print('corner types',len(cnt),'covered',sum(c for _,c in top)/W,'distances',nr)
cD=q12[:,3]; cDN=2*q12[:,3]+q12[:,4]; cN=-(q12[:,3]+q12[:,4]+q12[:,5]); ix={r:i for i,r in enumerate(R0)}; I=np.array([ix[r] for (r,s,t),_ in top]); J=np.array([ix[s] for (r,s,t),_ in top]); th=np.array([t for (r,s,t),_ in top]); w=np.array([c for _,c in top]); k3=np.round(th/(np.pi/6)); th=np.where(abs(th-k3*np.pi/6)<.006,k3*np.pi/6,th)
a=np.array([[*T('T40.pt',R[i],R[j],t),*T('T61.pt',R[i],R[j],t)] for i,j,t in zip(I,J,th)]); print('per triangle: T40 smooth %.2f raise %.2f | T61 smooth %.2f raise %.2f'%tuple(w@a))
RS=ctypes.CDLL('./box/reset2.so')
def both(nu,na,h):
    RR=np.ascontiguousarray(np.r_[R,R+h/2,R+h]); buf=np.zeros((3*nr,13,na),np.float32); lag=np.round(th/(2*np.pi/na)).astype(int); K=np.arange(na//2+1); mul=np.where((K==0)|(K==na//2),1,2)/na/na; cs=np.cos(np.outer(lag,K)*2*np.pi/na)*mul; o=np.zeros(2)
    for b in range(nu):
        u0,u1=np.pi/6*b/nu,np.pi/6*(b+1)/nu; hx=1/np.cos((u0+u1)/2)**2; D_.digits(3*nr,P(RR),ctypes.c_double(u0),ctypes.c_double(u1),na,12,ctypes.c_double(1/36),4,P(buf)); N=buf[:,1:]; X=np.stack([np.maximum(buf[:,:1]-N,0),N],1); a=X[:nr]; e=np.ascontiguousarray(X[nr:2*nr]-(a+X[2*nr:])/2); dl=np.zeros_like(e); rs=np.zeros_like(e); RS.reset2(ctypes.c_long(e.size//na),na,P(e),P(dl),P(rs)); W=np.array([np.pi*np.clip((hx-1-q/36)*36,0,1)/36*1e4/nu for q in range(12)])
        F=lambda a:np.fft.rfft(a,axis=-1); w3=lambda a,t:np.where((a>1e-6)&(a<1-1e-6),np.clip(a,1e-9,1)**t*np.clip(1-a,1e-9,1)**(1-t),0); g=lambda A,B,c:np.einsum('ilk,ilk,l,ik->i',A[I],np.conj(B[J]),c,cs,optimize=True).real; KK={(0,0):2*cD*W,(0,1):cDN*W,(1,0):cDN*W,(1,1):2*cN*W}
        f3,f5=F(w3(a,.75)),F(w3(a,.5)); gr,fd,fa,fr=F(np.maximum(abs(np.roll(a,-1,3)-a),abs(np.roll(a,1,3)-a))),F(dl),F(a),F(rs)
        for (p,q),c in KK.items(): f=f5 if p==q==1 else f3; o[0]+=w@g(f[:,p],f[:,q],c); o[1]+=w@(g(gr[:,p],fd[:,q],c)+g(fd[:,p],gr[:,q],c)+g(fa[:,p],fr[:,q],c)+g(fr[:,p],fa[:,q],c))
    return o
for p in ((16,1024,.016),(16,1024,.008),(16,1024,.004),(16,1024,.002),(32,2048,.004),(64,4096,.004),(64,4096,.002)): o=both(*p); print('bins %d cells %d step %.3f: per triangle tile %.2f distance %.2f sum %.2f'%(*p,*o,o.sum()),flush=True)
