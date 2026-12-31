"""terms of Phi without the kernels for some triangles: T40 (no losses) against T60; and U itself at grid nodes"""
import torch,numpy as np
D={k:torch.load(k,weights_only=False) for k in ('T40.pt','T60.pt')}; NS=D['T40.pt']['NS']; U=torch.load('U.pt',weights_only=False,mmap=True); g=U['g']
ZE={'T40.pt':np.arange(33)*32,'T60.pt':D['T60.pt']['ZE']}
def T(k,r,s,th):
    d=D[k]; f=lambda x:min(len(NS)-2,int(np.searchsorted(NS,x,'right')-1)); i,j=f(r),f(s); a=(r-NS[i])/(NS[i+1]-NS[i]); b=(s-NS[j])/(NS[j+1]-NS[j]); c=np.cos(th*np.arange(128)); q=lambda x,y:float(d['Q'][x,y].numpy()@c); z=int(np.searchsorted(ZE[k],th/np.pi*1024,'right')-1)
    return (1-a)*(1-b)*q(i,j)+a*(1-b)*q(i+1,j)+(1-a)*b*q(i,j+1)+a*b*q(i+1,j+1), float(d['Z'][i,j,min(z,d['Z'].shape[2]-1)])
def u(r,s,th): i,j=[int(abs(g-x).argmin()) for x in (r,s)]; return g[i],g[j],float(U['U'][i,j,int(round(th/np.pi*512))])
for tr in ((19.4,)*3,(22.55,2.,20.55),(15,15,15),(12,12,12),(30,30,2),(18.84,18.88,1.47),(19.4,1.,19.4),(9,9.04,.137),(6.02,6.03,.14),(3,3.02,.14),(2,2,2),(4,.14,4)):
    print(tr)
    for k in range(3): x,y=tr[(k+1)%3],tr[(k+2)%3]; th=float(np.arccos(np.clip((x*x+y*y-tr[k]**2)/(2*x*y),-1,1))); print('   (%.4g,%.4g,%.3f): T40 %.2f + %.2f | T60 %.2f + %.2f | U at (%.3f,%.3f) %.2f'%(x,y,th,*T('T40.pt',x,y,th),*T('T60.pt',x,y,th),*u(x,y,th)))
print('T nodes beyond 13:',NS[NS>13].round(2))
