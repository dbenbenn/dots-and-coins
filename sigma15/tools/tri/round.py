# cost of rounding the factor L to 2^-k, on Phi's kernel part, all else unchanged
import sys,os; sys.path.insert(0,'box'); import torch,numpy as np
torch.set_num_threads(4); torch.manual_seed(1)
d=torch.load('box/tab/g3/u8.pt',weights_only=False); L=d['L'].double(); nd=d['nodes'].double(); NM,B1,R=L.shape; n=15
print('max |L| by group: const column',L[0,0].abs().max().item(),'rest',L[:,1:].abs().max().item())
H=torch.tensor(np.load('box/tab/g3/u8.hard.npz')['C']).double()[:20000]; H=H[(H>0).all(1)]
def hat(r): i=(torch.searchsorted(nd,r.contiguous(),right=True)-1).clamp(0,len(nd)-2); return i,(r-nd[i])/(nd[i+1]-nd[i])
def ker(R,L):
    M=L@L.transpose(1,2); i,a=hat(R); D=M.sum(0); ln=2*M[0,0,1:]; D0=D.diagonal()[1:]; D1=D.diagonal(1)[1:]
    out=2*((1-a)**2*D0[i]+2*a*(1-a)*D1[i]+a*a*D0[i+1]+(1-a)*ln[i]+a*ln[i+1]).sum(1)/(n-2)+3*M[0,0,0]/((n-1)*(n-2)/2)
    for k in range(3):
        x,y=(k+1)%3,(k+2)%3; u=((R[:,x]**2+R[:,y]**2-R[:,k]**2)/(2*R[:,x]*R[:,y])).clamp(-1,1); cs=torch.cos(torch.acos(u)[:,None]*torch.arange(NM)); ix,iy=i[:,x]+1,i[:,y]+1; ax,ay=a[:,x,None],a[:,y,None]
        K=(1-ax)*(1-ay)*M[:,ix,iy].T+ax*(1-ay)*M[:,ix+1,iy].T+(1-ax)*ay*M[:,ix,iy+1].T+ax*ay*M[:,ix+1,iy+1].T; out=out+2*(K*cs).sum(1)
    return out
v=ker(H,L)
for k in (8,10,12,14,16,18):
    e=ker(H,torch.round(L*2**k)/2**k)-v; print('L in units 2^-%d: change of Phi max %.5f min %.5f'%(k,e.max(),e.min()))
# chord error of the kernels between angles pi/1024: crude Sum m^2 |2 M_m| step^2/8
M=L@L.transpose(1,2); m2=torch.arange(NM).double()**2
for N in (512,1024): 
    e=(2*M[:,1:,1:].abs()*m2[:,None,None]).sum(0)*(np.pi/N)**2/8; print('crude chord error per corner at %d angles: max %.4f, median %.5f'%(N,e.max(),e.median()))
