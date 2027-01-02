"""opt.py [ES] : best tail t and weights th_l of the credit (1-M+N) in the bands >= 3; ES = extra allowance per far side for the proof of the one-partner bound. Convex problem."""
import sys,glob; A=sys.argv; ES=float(A[1]) if len(A)>1 else 0.; BANDS=[int(c,16) for c in (A[2] if len(A)>2 else '3456')]
sys.argv=['x','6.4','.6']; sys.path.insert(0,'rotlat'); from tail import *; torch.set_num_threads(4)
F=[np.load(f'/tmp/rl15/om_{k}.npz') for k in range(4)]; r=np.concatenate([f['r'] for f in F]); o=np.concatenate([f['o'] for f in F]); j=np.argsort(r); r,o=r[j],o[j]; Ar=torch.tensor(F[0]['A']); q=Q
ip=lambda zz,c:torch.tensor(np.stack([np.interp(zz,r[r<=56],o[r<=56][:,c,l]) for l in range(12)],1))
far=r>=56; Mf,Nf=torch.tensor(o[far][:,0]),torch.tensor(o[far][:,1]); w3=torch.arange(12)<3; KNN=-2*(q[:,3]+q[:,4]+q[:,5])
Sf=-2/13*(((q[:,1]+q[:,3])*Mf+(q[:,2]+q[:,4]+q[:,5])*Nf)*w3).sum(1); Bf=(KNN*Nf*w3).sum(1); print('sup S_far %.3f sup B %.3f'%(Sf.max(),Bf.max()))
Mz,Nz=ip(zs,0),ip(zs,1); keep=torch.ones(len(zs),dtype=bool)
O=[np.load(f) for f in glob.glob('/tmp/rl15/onefar_*.npz')]; Y,Zz,X_,Bs=[np.concatenate([a[k] for a in O]) for k in ('y','z','x','base')]; _w=np.argsort(-(Bs+2*((rows(Y)+rows(Zz))@m0[-1]).numpy()))[:5000]; Y,Zz,X_,Bs=Y[_w],Zz[_w],X_[_w],Bs[_w]; fy,f_z=rows(Y),rows(Zz); My,Ny,M2,N2=ip(Y,0),ip(Y,1),ip(Zz,0),ip(Zz,1); Bs=torch.tensor(Bs).double()
def cp(th): return torch.stack([(th-.5385).clamp(min=0),(th-.218)/2,(th-.0384)/3,th/4]).amax(0).clamp(min=0)
def allphi(t,th):
    c=cp(th); a=(Ar*th).sum(); u=lambda M_,N_:((M_-N_)*th+N_*c).sum(1); v=((Mf-Nf)*th).sum(1); tt=t@t+2*kap@t
    s2=(Sf+v*(2/182+1/14)+1.5*Bf).max()+ES; s3=(Sf+v*(2/182+2/14)+Bf).max()+ES; s1=(Sf+v*2/182+2*Bf).max()+ES
    two=C0+4*tt/13+lz+2*(t@t)+4*(fz@t)+sz+2*s2-4*a/182-2*u(Mz,Nz)/14
    three=C0+6*tt/13+6*(t@t)+3*s3-6*a/182
    one=Bs+2*tt/13+2*(fy@t+f_z@t)+s1-2*a/182+(u(My,Ny)+u(M2,N2))/14
    return two+4*u(Mz,Nz)/14,three,one,(s1,s2,s3,a)
if __name__=='__main__':
    t=torch.tensor(np.load('rotlat/tail.npy')).requires_grad_(); p=torch.full((12,),.3,dtype=D); mb=torch.zeros(12,dtype=D); mb[BANDS]=1; p.requires_grad_(); opt=torch.optim.Adam([{'params':[t],'lr':.02},{'params':[p],'lr':.01}]); N=900
    for k in range(N):
        T_=.5*.05**(k/N); f=.02**(k/N); opt.param_groups[0]['lr']=.03*f; opt.param_groups[1]['lr']=.01*f; th=p.clamp(0,1)*mb; a,b,c,_=allphi(t,th); v=torch.cat([a,b[None],c]); l=T_*torch.logsumexp(v/T_,0); opt.zero_grad(); l.backward(); opt.step(); p.data.clamp_(0,1)
    with torch.no_grad(): a,b,c,s=allphi(t,p.clamp(0,1)*mb)
    print('two %.3f at z %.3f, three %.3f, one %.3f at (%.2f, %.2f)'%(a.max(),zs[a.argmax()],b,c.max(),Y[c.argmax()],Zz[c.argmax()]),'S-sides',[round(x.item(),2) for x in s],'theta',(p*mb).detach().numpy().round(2)[3:]); np.savez('/tmp/rl15/opt.npz',t=t.detach().numpy(),th=(p*mb).detach().numpy())
    j=a.argsort(descending=True)[:1200:100]; print([(round(zs[i],3),round(a[i].item(),2)) for i in j])
