"""dense.py T CERT lo1,lo2,lo3 hi1,hi2,hi3 [N] : largest Phi in one box, sampled densely (a third of the coordinates on the box's ends or next to a node), best ones climbed"""
import sys,os,time; a_=sys.argv; os.environ['NODES']='old'; os.environ.setdefault('SLOSS','.5'); import numpy as np,torch; torch.set_num_threads(6); sys.argv=['x',a_[1],a_[2],'0','x']; q={}; exec(open('box/train2.py').read().split("if __name__=='__main__'")[0],q); F=lambda R:torch.cat([(q['ker'](x.float())+q['lin'](x.float())).detach() for x in R.split(8000)])
lo,hi=[torch.tensor([float(x) for x in s.split(',')]).double() for s in a_[3:5]]; N=int(a_[5]) if len(a_)>5 else 2000000; ns=torch.tensor(np.asarray(q['NS'],float)); g=torch.Generator().manual_seed(3); B=[]
for _ in range(max(1,N//500000)):
    U=torch.rand(500000,3,generator=g).double(); R=lo+(hi-lo)*U; e=torch.rand(R.shape,generator=g)
    for k in range(3):
        c=torch.cat([ns[(ns>lo[k])&(ns<hi[k])],lo[k:k+1],hi[k:k+1]]); m=e[:,k]<.35; R[m,k]=(c[torch.randint(0,len(c),(int(m.sum()),),generator=g)]+(2*torch.randint(0,2,(int(m.sum()),),generator=g)-1)*1e-7*3).clamp(lo[k],hi[k])
    s=R.sort(1).values; R=R[s[:,0]+s[:,1]>s[:,2]*(1+1e-7)]; v=F(R); j=v.topk(400).indices; B.append((R[j],v[j]))
R,v=torch.cat([x for x,_ in B]),torch.cat([x for _,x in B])
for it in range(40):
    Q=(R.repeat_interleave(6,0)); Q=Q+(hi-lo)*.05*.75**(it%20)*torch.randn(Q.shape,generator=g).double()*(torch.rand(Q.shape,generator=g)<.5); Q=torch.minimum(torch.maximum(Q,lo),hi); s=Q.sort(1).values; w=torch.where(s[:,0]+s[:,1]>s[:,2]*(1+1e-7),F(Q),torch.tensor(-99.)); w,i=w.view(-1,6).max(1); Q=Q.view(-1,6,3)[torch.arange(len(R)),i]; m=w>v; R[m]=Q[m]; v[m]=w[m]
j=v.argsort(descending=True)[:200:25]; [print('%.4f'%v[k],R[k].numpy().round(7)) for k in j]
