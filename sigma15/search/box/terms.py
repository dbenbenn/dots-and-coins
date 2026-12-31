import torch,numpy as np
D={k:torch.load(k,weights_only=False) for k in ('T40.pt','T51.pt')}; NS=D['T40.pt']['NS']
def T(d,r,s,th):
    f=lambda x:(min(len(NS)-2,int(np.searchsorted(NS,x,'right')-1)),); i,=f(r); j,=f(s); a=(r-NS[i])/(NS[i+1]-NS[i]); b=(s-NS[j])/(NS[j+1]-NS[j]); c=np.cos(th*np.arange(d['Q'].shape[2])); q=lambda x,y:float(d['Q'][x,y].numpy()@c); return (1-a)*(1-b)*q(i,j)+a*(1-b)*q(i+1,j)+(1-a)*b*q(i,j+1)+a*b*q(i+1,j+1), float(d['Z'][i,j,min(31,int(th/np.pi*32))])
for tr in ((9.,9.0416,.1371),(9.,9.04,.6),(3.,3.02,.14),(3.,3.02,.6),(6.02,6.03,.14),(1.,1.02,.14),(2.,2.,2.),(4.0001,.14,4.),(9,7,3)):
    s='%s: '%(tr,)
    for k in range(3): x,y=tr[(k+1)%3],tr[(k+2)%3]; th=np.arccos(np.clip((x*x+y*y-tr[k]**2)/(2*x*y),-1,1)); a,b=T(D['T40.pt'],x,y,th),T(D['T51.pt'],x,y,th); s+=' (%.3g,%.3g,%.3f): %.2f+%.2f -> %.2f+%.2f;'%(x,y,th,*a,*b)
    print(s)
# profile of the difference in the angle, equal distances
for r in (1.,3.,6.03,8.95): print('equal distance',r,[(t,round(sum(T(D['T51.pt'],r,r,t))-sum(T(D['T40.pt'],r,r,t)),2)) for t in (0,.005,.01,.02,.04,.08,.2,1.)])
