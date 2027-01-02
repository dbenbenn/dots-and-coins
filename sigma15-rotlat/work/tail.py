"""tail.py [S_far] [B]: best constant row t of the kernels (mode 0) for distances > 56: minimize the largest Phi over the triangles with a far side,
far partners: no N in bands >= 3 (S_far = bound of their one-partner term), pair terms with a far partner bounded by B."""
import sys; A=sys.argv; SF=float(A[1]) if len(A)>1 else 6.4; BF=float(A[2]) if len(A)>2 else .6
sys.argv=['x']; sys.path.insert(0,'rotlat'); from phi1 import *
g=np.load('box/tab/g41/T.pt.side.npz'); kap=L[0,0]; m0=L[0]
def rows(z):
    z=np.clip(z,.001,56-1e-9); i=np.clip(np.searchsorted(nd.numpy(),z,'right')-1,0,len(nd)-2); a=torch.tensor((z-nd.numpy()[i])/(nd.numpy()[i+1]-nd.numpy()[i]))[:,None]; return (1-a)*m0[i+1]+a*m0[i+2]
zs=np.unique(np.r_[np.geomspace(.0005,.3,60),np.arange(.3,12,.01),np.arange(1.45,1.48,.001),np.arange(12,56,.04)]); fz=rows(zs); sz=torch.tensor(np.interp(zs,g['g'],g['s'])); lz=torch.tensor([lin(z) for z in zs]); kf=fz@m0.T@torch.zeros(len(m0),dtype=D) if 0 else fz
# lin(t)=2(|t|^2+2 k t)/13, P(x,y)=2 <fx,fy> for mode 0
def two(t): return C0+2*2*(t@t+2*kap@t)/13+lz+2*(t@t)+4*(fz@t)+2*SF+sz+3*BF
def three(t): return C0+3*2*(t@t+2*kap@t)/13+6*(t@t)+3*SF+3*BF
if __name__=='__main__':
    t=m0[-1].clone().requires_grad_(); print('start: two %.3f three %.3f'%(two(t).max(),three(t)))
    opt=torch.optim.Adam([t],lr=.02)
    for k in range(4000):
        T_=.3*.1**(k/4000*1.5); opt.param_groups[0]['lr']=.02*.01**(k/4000); v=torch.cat([two(t),three(t)[None]]); l=T_*torch.logsumexp(v/T_,0); opt.zero_grad(); l.backward(); opt.step()
    v=two(t).detach(); j=v.argsort(descending=True)[:1500:150]; print('end: two %.3f three %.3f; worst z'%(v.max(),three(t)),[(round(zs[i],3),round(v[i].item(),2)) for i in j]); np.save('rotlat/tail.npy',t.detach().numpy()); print('move of t',(t-m0[-1]).norm().item(),t.norm().item(),kap.norm().item())
