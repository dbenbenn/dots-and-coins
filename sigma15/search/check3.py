"""check3.py N QFILE 0 CERT.pt: stress test of a triangle certificate: 1M fresh triangles (a third with sides up to 4(N-1)), climbing from the worst, then 131072 rotations."""
import sys; from tp3 import *
torch.manual_seed(77); setup(8192,(.11,.23)); V=[];Cs=[]
def far(N):
    a=14*torch.exp(torch.rand(N)*np.log(4*(n-1)/14)); b=torch.where(torch.rand(N)<.5,a+4*(torch.rand(N)-.5),torch.rand(N)*60).clamp(2e-3,4*(n-1)); lo=(a-b).abs(); hi=(a+b).clamp(max=4.*(n-1)); C=torch.stack([a,b,torch.maximum(lo+(hi-lo)*torch.rand(N),torch.tensor(2e-3))],1); return C[ok(C)]
with torch.no_grad():
    for t in range(30):
        C=sample(40000) if t%3 else far(40000); g=base(C); v=ker(C)+g; j=v.argsort(descending=True)[:700]; Cs.append(climb(C[j],g[j],25)); V.append((v.max().item()*tri,t%3))
    print('fresh random: near %.0f, far %.0f'%(max(v for v,t in V if t),max(v for v,t in V if not t)),flush=True)
    C=torch.cat([c for c,_ in Cs]); g=torch.cat([x for _,x in Cs]); v=ker(C)+g; print('after climbing: %.0f'%(v.max()*tri),flush=True)
    C=C[v.argsort(descending=True)[:6000]]; setup(131072,(.37,.61)); w=ker(C)+base(C); j=w.argmax(); print('worst 6000 of these with 131072 samples: %.0f at'%(w[j]*tri),C[j].numpy().round(4))
