"""export.py T.pt CERT.pt OUT.bin (run in fifteen/ with ./py box/export.py): tables for box/bb15.cpp; checks the assembled Phi_T against sur2.lin on random triangles.
Phi = c0 + sum_sides S(r) + sum_corners [F(r,s,u) + raise], F piecewise bilinear on the merged nodes, u = cos(angle)."""
import sys,os; sys.path.insert(0,os.getcwd()); a_=sys.argv; out=a_[3]; os.environ.setdefault('TH','12')
sys.argv=['sur2.py','train',a_[1],'0',a_[2]]; exec(open('sur2.py').read().split("opt=torch.optim")[0]); L=L.detach()
lo=[l for l,v in enumerate(lp.LV) if v[0]!='hi']; print('max |quadratic coefficients| of q on the low levels',abs(q[lo,3:]).max())
MN=np.unique(np.r_[NS,[x for x in nodes.numpy() if x>NS[0] and abs(NS-x).min()>1e-8]]); m=len(MN); print('merged nodes',m)
Lm=L*mask[:,:,None]; M=Lm@Lm.transpose(1,2); r=torch.tensor(MN)
i,a=hat(r); ph=torch.zeros(m,B+1); ph[torch.arange(m),i+1]=1-a; ph[torch.arange(m),i+2]+=a
i,a=hatS(r); a=torch.where(r>=NS[-1]-1e-6,torch.ones(m),a); pq=torch.zeros(m,BS); pq[torch.arange(m),i]=1-a; pq[torch.arange(m),i+1]=a; cell=i.numpy()
CO=torch.einsum('ip,pqm,jq->ijm',pq,Q,pq); CO[:,:,:NM]+=2*torch.einsum('ip,mpq,jq->ijm',ph,M,ph)
NTH=1024; th=torch.arange(NTH+1)*np.pi/NTH; u=torch.cos(th); k=torch.arange(MT).double()[:,None]
T0=torch.cos(k*th); s=torch.sin(th); G=torch.zeros_like(T0); H_=torch.zeros_like(T0); I=slice(1,NTH)
G[:,I]=k*torch.sin(k*th[I])/s[I]; sg=(-1.)**k[:,0]; G[:,0]=k[:,0]**2; G[:,NTH]=-sg*k[:,0]**2
H_[:,I]=(u[I]*G[:,I]-k*k*T0[:,I])/s[I]**2; H_[:,0]=k[:,0]**2*(k[:,0]**2-1)/3; H_[:,NTH]=sg*H_[:,0]
I,J=np.tril_indices(m); c=CO[I,J]
f=open(out,'wb'); f.write(np.array([m,NTH,BS,ZB],np.int32).tobytes()); f.write(MN.tobytes()); f.write(cell.astype(np.int32).tobytes())
for A in (T0,G,H_): f.write((c@A).numpy().astype(np.float32).tobytes())
f.write(Z.numpy().astype(np.float32).tobytes())
# one-side function
g1=np.unique(np.r_[np.arange(.001,.1,1/65536),np.arange(.1,1,1/16384),np.arange(1,10.2,1/8192),np.arange(10.2,56,1/512),56.]); g1=np.sort(np.r_[g1[np.abs(g1[:,None]-np.array(SP)).min(1)>1.5e-7],MN]); g1=np.unique(g1)
setup.__globals__['lib']=ctypes.CDLL(H+'/q.so'); setup(65536); X=np.zeros((len(g1),2,2)); X[:,1,0]=g1; F=feat(X).reshape(len(g1),-1,6); W=F[0,:,0]/2
Sv=-(F[...,1]@(q[:,1]+q[:,3])+F[...,2]@(q[:,2]+q[:,4]+q[:,5]))/(n-2)
i,a=hat(torch.tensor(g1)); D=M.sum(0); ln=2*M[0,0,1:]; d=(1-a)**2*D[i+1,i+1]+2*a*(1-a)*D[i+1,i+2]+a*a*D[i+2,i+2]+(1-a)*ln[i]+a*ln[i+1]; Sv=Sv+2*d.numpy()/(n-2)
c0=float(3*M[0,0,0]/((n-1)*(n-2)/2)-(const(n)+n*(q[:,0]*W).sum())/tri)
f.write(np.array([len(g1)],np.int32).tobytes()); f.write(g1.tobytes()); f.write(Sv.tobytes()); f.write(np.array([c0]).tobytes()); f.close()
setup(S); C=sample(4000)[:2000]; C=C[C.min(1).values>.0011]; ref=(ker(C)+lin(C)).numpy(); R=corner(C).numpy(); mine=c0+sum(np.interp(C[:,k].numpy(),g1,Sv) for k in range(3))
def F1(R):
    i=np.clip(np.searchsorted(MN,R[:,0],'right')-1,0,m-2); j=np.clip(np.searchsorted(MN,R[:,1],'right')-1,0,m-2); a=(R[:,0]-MN[i])/(MN[i+1]-MN[i]); b=(R[:,1]-MN[j])/(MN[j+1]-MN[j]); cs=np.cos(R[:,2:3]*np.arange(MT)); t=lambda p,r:(CO[p,r].numpy()*cs).sum(1)
    return (1-a)*(1-b)*t(i,j)+a*(1-b)*t(i+1,j)+(1-a)*b*t(i,j+1)+a*b*t(i+1,j+1)+Z.numpy()[cell[i],cell[j],np.clip((R[:,2]/np.pi*ZB).astype(int),0,ZB-1)]
mine=mine+F1(R).reshape(3,-1).sum(0); e=mine-ref; print('c0 %.3f; assembled minus original on %d triangles: median %.4f max |.| %.4f; worst ref %.3f'%(c0,len(e),np.median(e),abs(e).max(),ref.max()))
np.savez(out+'.test.npz',C=C.numpy(),v=mine)
