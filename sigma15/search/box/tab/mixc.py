"""mixc.py OUT.pt T A.pt B.pt : certificate with matrices (1-T) M_A + T M_B (as avg.py)"""
import sys,torch
o,t,a,b=sys.argv[1:]; t=float(t); C=[torch.load(f,weights_only=False) for f in (a,b)]; c=C[0]
assert len(C[1]['nodes'])==len(c['nodes']) and all(abs(float(x)-float(y))<1e-12 for x,y in zip(C[1]['nodes'],c['nodes'])) and torch.equal(torch.as_tensor(C[1]['q']),torch.as_tensor(c['q']))
M=sum(u*d['L'].double()@d['L'].double().transpose(1,2) for u,d in zip((1-t,t),C)); w,V=torch.linalg.eigh(M); L=(V*w.clamp(min=0).sqrt()[:,None,:]).flip(2); L[M.diagonal(dim1=1,dim2=2)==0]=0; torch.save({**c,'L':L.to(c['L'].dtype)},o)
