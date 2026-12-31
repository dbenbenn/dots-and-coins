"""buildT.py OUT.pt [MT=128] [ZB=32]: smooth bound T of the pair term from exact tables (fastv.py) instead of random samples. Format of sur2.py. Prints the raise per region, against the old T33.pt."""
import sys,os,time; sys.path.insert(0,'box'); import numpy as np,torch; from fastv import gram
torch.set_num_threads(int(os.environ.get('TH','14'))); out=sys.argv[1]; MT=int(sys.argv[2]) if len(sys.argv)>2 else 128; ZB=int(sys.argv[3]) if len(sys.argv)>3 else 32; NK=512
old=torch.load('T33.pt',weights_only=False); NS=old['NS']; BS=len(NS); g=[]; cellf=[]
for i in range(BS-1):
    w=NS[i+1]-NS[i]; k=1 if w<1e-6 else 2 if w<.01 else 4 if w<.2 else 8; x=NS[i]+w*np.arange(k)/k; g+=list(x); cellf+=[i]*k
g.append(NS[-1]); cellf.append(BS-2); g=np.array(g); cellf=np.array(cellf); nf=len(g); node=np.searchsorted(g,NS); print('nodes',BS,'fine distances',nf,flush=True)
C=gram(g,NK,64,4096,2,2,True); t0=time.time()
k=torch.arange(MT); Qk=C[:MT][:,node][:,:,node]*((1-(k/MT)**2)**2)[:,None,None].float()
Ph=torch.zeros(nf,BS); a=torch.tensor((g-NS[cellf])/(NS[cellf+1]-NS[cellf])).float(); I=torch.arange(nf); c=torch.tensor(cellf); Ph[I,c]=1-a; Ph[I,c+1]+=a
C[:MT]-=torch.einsum('ip,kpq,jq->kij',Ph,Qk,Ph); nth=1024; cs=torch.cos(torch.arange(nth+1)*np.pi/nth*torch.arange(NK)[:,None]).float()
Z=torch.zeros(BS,BS,ZB); per=nth//ZB; bins=[(z*per,(z+1)*per+1) for z in range(ZB)]
for i in range(nf):
    e=C[:,i,:].T@cs; m=torch.stack([e[:,a:b].max(1).values for a,b in bins],1)          # fine j x bins
    # a fine point belongs to its cell and, at a node, also to the cell before
    ci=[cellf[i]]+([cellf[i]-1] if g[i]==NS[cellf[i]] and cellf[i]>0 else []); at=torch.tensor((g==NS[cellf])&(cellf>0))
    mj=torch.zeros(BS,ZB); mj.scatter_reduce_(0,c[:,None].expand(-1,ZB),m,'amax'); mj.scatter_reduce_(0,(c[at]-1)[:,None].expand(-1,ZB),m[at],'amax')
    for x in ci: Z[x]=torch.maximum(Z[x],mj)
Z=torch.maximum(Z,Z.transpose(0,1)); torch.save({'Q':Qk.permute(1,2,0).double(),'Z':Z.double(),'NS':NS,'q':old['q']},out); print('raise %.0fs'%(time.time()-t0))
Zo=old['Z'].float(); lo=NS[:-1]; reg=((0,.05),(.05,.3),(.3,1),(1,1.9),(1.9,2.1),(2.1,4),(4,10),(10,60)); print('mean raise per pair of regions: new / old')
for a,b in reg:
    s='[%g,%g) '%(a,b)
    for c_,d in reg:
        if c_>a: break
        m1=np.where((lo>=a)&(lo<b))[0]; m2=np.where((lo>=c_)&(lo<d))[0]; s+=' %.2f/%.2f'%(Z[m1][:,m2].mean(),Zo[m1][:,m2].mean())
    print(s)
dq=(Qk.permute(1,2,0).double()-old['Q']); print('change of Q: mode 0 mean %.3f, rms %.3f; other modes rms %.4f'%(dq[...,0].mean(),dq[...,0].std(),dq[...,1:].std()))
