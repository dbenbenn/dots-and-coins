"""stress.py T.pt CERT.pt SECONDS: adversarial search for triangles with Phi_T >= 0 (certificate against the smooth bound); writes the worst to stress.npz"""
import sys,time as tm; a_=sys.argv; sys.argv=['sur2.py','train',a_[1],'0',a_[2]]; end=tm.time()+float(a_[3]); exec(open('sur2.py').read().split("opt=torch.optim")[0]); torch.manual_seed(int(tm.time()))
sp=torch.tensor(np.r_[SP,LL[1:12],.02,.05]); W=[]; N=0
with torch.no_grad():
    def near(N):   # sides close to kinks and lattice distances
        c=sp[torch.randint(len(sp),(N,3))]+10**(-1-4*torch.rand(N,3))*torch.randn(N,3).sign(); f=sample(3*N)[:N]; m=torch.rand(len(f),3)<.75; c=torch.where(m,c[:len(f)],f).clamp(min=2e-3); return c[ok(c)]
    while tm.time()<end:
        A=torch.cat([sample(40000),near(120000)]); g=lin(A); v=ker(A)+g; N+=len(A); j=v.argsort(descending=True)[:3000]; raw=v.max().item(); A,g=climb(A[j],g[j],25); v=ker(A)+g; j=v.argsort(descending=True)[:400]; W.append((A[j],v[j])); print('%d triangles: raw max %.2f, after climbing %.2f at %s, positive %d of %d'%(N,raw,v.max(),A[v.argmax()].numpy().round(5),(v>0).sum(),len(v)),flush=True)
A=torch.cat([a for a,_ in W]); v=torch.cat([b for _,b in W]); j=v.argsort(descending=True); np.savez('stress.npz',C=A[j].numpy(),v=v[j].numpy()); print('worst'); print(torch.cat([A[j[:200:8]],v[j[:200:8],None]],1).numpy().round(4))
