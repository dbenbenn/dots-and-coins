"""tiny.py T.pt CERT.pt ... : largest Phi of triangles with largest side <= .002 (a million sampled, the best climbed on a shrinking cloud), by the smallest cells of the Lean check: sides in units of the first node"""
import sys,os; import numpy as np,torch; Tf,cs=sys.argv[1],sys.argv[2:]; torch.set_num_threads(4); os.environ['NODES']='old'; os.environ.setdefault('SLOSS','.5'); src=open('box/train2.py').read().split("if __name__=='__main__'")[0]
for c in cs:
    q={}; sys.argv=['x',Tf,c,'0','x']; exec(src,q); g=torch.Generator().manual_seed(3)
    def F(R):
        with torch.no_grad(): return torch.cat([q['ker'](x)+q['lin'](x) for x in R.split(4000)])
    def clean(R): R=R.sort(1,descending=True).values; return R[(R[:,0]<=.002)&(R[:,2]>1e-6)&(R[:,1]+R[:,2]>R[:,0]*(1+1e-7))]
    n=150000; a=.002*torch.rand(n,generator=g)**.7; b=a*(1-.5*torch.rand(n,generator=g)); u=torch.rand(n,generator=g)**2; R=clean(torch.stack([a,b,(a-b)+(2*b-a).clamp(min=0)*u+1e-8],1).float())
    k=lambda x:(x>.001).long(); 
    for lab in ((0,0,0),(1,0,0),(1,1,0),(1,1,1)):
        s=lambda R:R[(k(R)==torch.tensor(lab)).all(1)]; X=s(R); v=F(X)
        for it in range(12): j=v.topk(min(60,len(v))).indices; Y=X[j]; W=[Y]+[Y*(1+.2*.6**it*torch.randn(Y.shape,generator=g)) for _ in range(12)]; X=s(clean(torch.cat(W))); v=F(X)
        i=v.argmax(); print(os.path.basename(c),lab,'largest Phi %.3f'%v[i],'at',[round(float(x)*1000,4) for x in X[i]],flush=True)
