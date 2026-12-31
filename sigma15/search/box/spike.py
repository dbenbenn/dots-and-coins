import torch,numpy as np
d=torch.load('U3.pt',weights_only=False); g=d['g']; nf=len(g); U=torch.from_file('U3.raw',shared=True,size=nf*nf*513,dtype=torch.float32).view(nf,nf,513); T=torch.load('T70.pt',weights_only=False); NS=T['NS']; ZE=T['ZE']
from fastv import gram
for r in (12.1,19.25,33.24,3.4641,6.):
    i=int(abs(g-r).argmin()); a=171; print('r %.3f (grid step %.3f)'%(g[i],g[i+1]-g[i])); print('  U against the angle around 60 deg:',U[i,i,a-12:a+13:3].numpy().round(2)); print('  U against s-r at 60 deg:',[(round(float(g[j]-g[i]),3),round(float(U[i,j,a]),2)) for j in range(i-6,i+7,2)])
    C=gram(np.array([g[i],g[i]+1e-6]),1024,32,4096,2,2); k=np.arange(1024); print('  -v without losses:',[round(float((C[:,0,0].numpy()*np.cos(k*t*np.pi/512)).sum()),2) for t in range(a-12,a+13,3)])
    n=min(len(NS)-2,int(np.searchsorted(NS,g[i],'right')-1)); th=np.pi/3; c=np.cos(th*np.arange(128)); z=np.searchsorted(ZE,1024/3,'right')-1; print('  T at the nodes of the cell:',[round(float(T['Q'][p,q].numpy()@c),2) for p in (n,n+1) for q in (n,n+1)],'raise %.2f'%float(T['Z'][n,n,z]),'cell',NS[n],NS[n+1])
