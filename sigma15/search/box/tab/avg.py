"""avg.py OUT.pt A.pt B.pt ... : the certificate whose matrices M_q = L_q L_q^T are the mean of those of A, B, ... Phi is linear in M, so it is the mean of theirs: isolated maxima that differ from run to run are flattened"""
import sys,torch
C=[torch.load(f,weights_only=False) for f in sys.argv[2:]]; c=C[0]
for d in C[1:]: assert len(d['nodes'])==len(c['nodes']) and all(abs(float(x)-float(y))<1e-12 for x,y in zip(d['nodes'],c['nodes'])) and torch.equal(torch.as_tensor(d['q']),torch.as_tensor(c['q']))
M=sum(d['L'].double()@d['L'].double().transpose(1,2) for d in C)/len(C); w,V=torch.linalg.eigh(M); print('smallest eigenvalue %.1e, largest %.2f'%(w.min(),w.max())); L=V*w.clamp(min=0).sqrt()[:,None,:]; L=L.flip(2)
z=(M.diagonal(dim1=1,dim2=2)==0); L[z]=0          # rows that are zero stay zero
print('columns',L.shape[2],'| error of M %.1e'%(L@L.transpose(1,2)-M).abs().max()); torch.save({**c,'L':L.to(c['L'].dtype)},sys.argv[1])
