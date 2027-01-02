"""one_far.py: case (b): x > 56 far, y, z <= 56 near, y + z >= x: largest Phi with S_far, table T(y,z), tail t (rotlat/tail.npy), on a random sample + climb"""
import sys,os; A=sys.argv; SF=float(A[1]); BF=float(A[2]); tl=A[3]; os.environ.update(NODES='old',SLOSS='.5',TH='8')
sys.argv=['x','box/tab/g41/T.pt','box/tab/cert-o31.pt','0','x']; exec(open('box/train2.py').read().split("if __name__=='__main__'")[0])
Q=(L*mask[:,:,None]).detach(); M=Q@Q.transpose(1,2); t=torch.tensor(np.load(tl)).float() if tl!='56' else Q[0,-1]; k0=Q[0,0]
C0=C1+3*M[0,0,0]/91; print('C0',C0.item())
def phi(y,z,x):
    R=torch.stack([y,z],1); i,a=hat(R); f=lambda s:(1-a[:,s,None])*Q[0,i[:,s]+1]+a[:,s,None]*Q[0,i[:,s]+2]; fy,fz=f(0),f(1)
    D=M.sum(0); D0=D.diagonal()[1:]; D1=D.diagonal(1)[1:]; ln=2*M[0,0,1:]; o=2*((1-a)**2*D0[i]+2*a*(1-a)*D1[i]+a*a*D0[i+1]+(1-a)*ln[i]+a*ln[i+1]).sum(1)/13+2*(t@t+2*k0@t)/13+C0+2*(fy@t+fz@t)+SF+2*BF
    j=(torch.searchsorted(G1,R.contiguous(),right=True)-1).clamp(0,len(G1)-2); b=((R-G1[j])/(G1[j+1]-G1[j])).clamp(min=0).float(); o=o+((1-b)*S1[j]+b*S1[j+1]).sum(1)
    u=((y*y+z*z-x*x)/(2*y*z)).clamp(-1,1); W=B+1; Mf=M.permute(1,2,0).reshape(-1,NM); cs=torch.cos(torch.acos(u)[:,None]*modes).float(); ix,ax,iy,ay=i[:,0]+1,a[:,0,None],i[:,1]+1,a[:,1,None]; q=ix*W+iy
    K=(1-ax)*(1-ay)*Mf[q]+ax*(1-ay)*Mf[q+W]+(1-ax)*ay*Mf[q+1]+ax*ay*Mf[q+W+1]; o=o+2*(K*cs).sum(1)
    r=R.clamp(min=float(NS[0]),max=float(NS[-1])-1e-6); i=(torch.searchsorted(NT,r.contiguous(),right=True)-1).clamp(0,BS-2); a=((r-NT[i])/(NT[i+1]-NT[i])).float(); h=torch.acos(u)/np.pi*NTH; k=h.long().clamp(0,NTH-1); f_=(h-k).float(); ix,iy,ax,ay=i[:,0],i[:,1],a[:,0],a[:,1]; v=lambda p,q:(1-f_)*TT[p,q,k]+f_*TT[p,q,k+1]; T=(1-ax)*(1-ay)*v(ix,iy)+ax*(1-ay)*v(ix+1,iy)+(1-ax)*ay*v(ix,iy+1)+ax*ay*v(ix+1,iy+1)+rz(ix,iy,ax,ay,zix[k]); return o+T,T
if __name__=='__main__':
    N=400000; best=[]
    z=torch.where(rd(N)<.5,56*rd(N).double(),10**(-3+4.7*rd(N).double())).clamp(1e-3,56); y=torch.maximum(56-z*rd(N).double(),torch.tensor(28.)); x=56+(y+z-56).clamp(min=0)*rd(N).double(); w=(y+z>56)&(z<=y); y,z,x=y[w],z[w],x[w]; v,T=phi(y,z,x)
    for _ in range(40):
        s=10**(-3*rd(len(y),1).double()); d=s*torch.randn(len(y),2); Y=(y+d[:,0]).clamp(28,56); Z=(z+d[:,1]*z.clamp(max=1)).clamp(1e-3,56); X=torch.minimum(torch.maximum(x+s[:,0]*torch.randn(len(y)),torch.tensor(56.)),Y+Z); g_=(Y+Z>56); nv,nT=phi(Y,Z,X); m=g_&(nv>v); y,z,x,v,T=[torch.where(m,p,q) for p,q in ((Y,y),(Z,z),(X,x),(nv,v),(nT,T))]
    f0=lambda r:(lambda i,a:(1-a[:,0,None])*Q[0,i[:,0]+1]+a[:,0,None]*Q[0,i[:,0]+2])(*hat(r[:,None]))
    ty,tz=f0(y)@t,f0(z)@t; base=v-SF-2*BF-2*(t@t+2*k0@t)/13-2*(ty+tz)          # Phi without what depends on t and on the far side
    m=v>v.max()-6; key=torch.stack([(y*20).round(),(z.clamp(min=.05)*20).round()],1)[m]; _,inv=torch.unique(key,dim=0,return_inverse=True); vm=v[m]; o=vm.argsort(); best=torch.zeros(int(inv.max())+1).long(); best[inv[o]]=o
    p=torch.nonzero(m)[:,0][best]; np.savez('/tmp/rl15/onefar_'+os.path.basename(tl)+'.npz',x=x[p].numpy(),y=y[p].numpy(),z=z[p].numpy(),base=base[p].numpy()); print(len(p),v.max())
