"""fastv.py: cosine modes of -v(r, s, .) (pair term, units 1e-4) for ALL pairs of a list of distances, by Gram products of the Fourier modes of the digits.
gram(R, NK, nu, na, ns) -> C[k, i, j], -v(R_i, R_j, theta) = sum_k C[k,i,j] cos(k theta)."""
import numpy as np,ctypes,torch,time,os
D_=ctypes.CDLL('./box/dig.so'); P=lambda a:a.ctypes.data_as(ctypes.c_void_p)
q12=np.load('q15.npz')['q'].reshape(-1,6)[-12:]
def gram(R,NK=512,nu=64,na=4096,ns=2,K=2,log=False):
    R=np.ascontiguousarray(R,float); nr=len(R); nb=12*ns; C=torch.zeros(NK,nr,nr,dtype=torch.float32); buf=np.zeros((nr,nb+1,na),np.float32); t0=time.time(); td=0
    ev=[np.linalg.eigh(np.array([[2*q[3],q[4]],[q[4],2*q[5]]])) for q in q12]      # in (M, N): 2 q3 MM' + q4 (MN'+NM') + 2 q5 NN'
    for b in range(nu):
        u0,u1=[np.pi/6*(b+e)/nu for e in (0,1)]; hx=1/np.cos((u0+u1)/2)**2; t=time.time(); D_.digits(nr,P(R),ctypes.c_double(u0),ctypes.c_double(u1),na,nb,ctypes.c_double(1/36/ns),K,P(buf)); td+=time.time()-t
        fe=[]; sg=[]; A=torch.from_numpy(buf)
        for l in range(nb):
            W=np.pi*np.clip((hx-1-l/36/ns)*36*ns,0,1)/36/ns*1e4/nu
            if W<=0: continue
            w,V=ev[l//ns]
            for e in range(2):
                if abs(w[e])<1e-7: continue
                fe.append(float(np.sqrt(W*abs(w[e])))*(float(V[0,e])*A[:,0]+float(V[1,e])*A[:,l+1])); sg.append(-np.sign(w[e]))
        F=torch.fft.rfft(torch.stack(fe,1),dim=2)[:,:,:NK]/na; F=torch.cat([F.real,F.imag],1).permute(2,0,1).contiguous(); s=torch.tensor(np.r_[sg,sg],dtype=torch.float32)
        torch.baddbmm(C,F*s,F.transpose(1,2),out=C)
    k=torch.arange(NK).double(); at=(torch.sinc(k/na)**-2)*2; at[0]/=2; C*=at.float()[:,None,None]
    if log: print('gram: %d distances, %d modes, %.0fs (digits %.0fs)'%(nr,NK,time.time()-t0,td),flush=True)
    return C
if __name__=='__main__':
    torch.set_num_threads(14); import sys; sys.argv=['x','15']; sys.path.insert(0,'.'); import lp
    rng=np.random.default_rng(0); R=np.sort(np.r_[rng.uniform(.05,9,34),2-1e-4,2+1e-4,.5,1.46,3.3,12.]); 
    lib=ctypes.CDLL('./cnt.so'); lp.setup.__globals__['lib']=lib; S=1<<20; lp.setup(S); q=np.load('q15.npz')['q'].reshape(-1,6).copy(); q[[i for i,v in enumerate(lp.LV) if v[0]!='hi']]=0
    N=400; i,j=rng.integers(0,40,(2,N)); th=rng.uniform(0,np.pi,N); X=np.ascontiguousarray(np.stack([R[i],R[j],th],1)); o=np.zeros(N); lib.pairval(N,P(X),P(np.ascontiguousarray(q,np.float32)),P(o)); ref=-o
    for NK,nu,ns in ((512,32,1),(512,64,1),(1024,64,1),(1024,64,2),(1024,128,3)):
        C=gram(R,NK,nu,4096,ns,3 if nu>64 else 2,True); val=(C[:,i,j].double().numpy()*np.cos(np.arange(NK)[:,None]*th)).sum(0); e=val-ref; print('modes %d, bins %d, bands x%d: error median |.| %.4f, 90%% %.4f, max %.3f, mean %.4f (rms of -v about its mean %.2f)'%(NK,nu,ns,np.median(abs(e)),np.quantile(abs(e),.9),abs(e).max(),e.mean(),ref.std()))
