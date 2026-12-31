"""export2.py T.pt CERT.pt OUT.bin : tables for bb15 / thin from T, a certificate of train2.py and the cached one-side means (no sampling). Checks against train2's own Phi."""
import sys,os; sys.path.insert(0,'box'); a_=sys.argv; out=a_[3]; sys.argv=['x',a_[1],a_[2],'0','x']; os.environ['NODES']='old'
src=open('box/train2.py').read().split("NP=int(")[0]; exec(src); L=(L*mask[:,:,None]).detach().double()
MN=np.unique(np.r_[NS,[x for x in nn if x>NS[0] and abs(NS-x).min()>1e-8]]); m=len(MN); r=torch.tensor(MN); M=L@L.transpose(1,2)
i,a=hat(r); ph=torch.zeros(m,B+1).double(); I=torch.arange(m); ph[I,i+1]=1-a.double(); ph[I,i+2]+=a.double()
i=(torch.searchsorted(NT,r,right=True)-1).clamp(0,BS-2); a=((r-NT[i])/(NT[i+1]-NT[i])).double(); pq=torch.zeros(m,BS).double(); pq[I,i]=1-a; pq[I,i+1]=a; cell=i.numpy()
CO=torch.einsum('ip,pqm,jq->ijm',pq.float(),Qm,pq.float()); CO[:,:,:NM]+=(2*torch.einsum('ip,mpq,jq->ijm',ph,M,ph)).float()
th=torch.arange(NTH+1).double()*np.pi/NTH; u=torch.cos(th); k=torch.arange(MT).double()[:,None]; T0=torch.cos(k*th); s=torch.sin(th); G=torch.zeros_like(T0); H_=torch.zeros_like(T0); J=slice(1,NTH)
G[:,J]=k*torch.sin(k*th[J])/s[J]; sg=(-1.)**k[:,0]; G[:,0]=k[:,0]**2; G[:,NTH]=-sg*k[:,0]**2; H_[:,J]=(u[J]*G[:,J]-k*k*T0[:,J])/s[J]**2; H_[:,0]=k[:,0]**2*(k[:,0]**2-1)/3; H_[:,NTH]=sg*H_[:,0]
I,J=np.tril_indices(m); c=CO[I,J]; f=open(out,'wb'); f.write(np.array([m,NTH,BS,ZB],np.int32).tobytes()); f.write(MN.tobytes()); f.write(cell.astype(np.int32).tobytes()); f.write(zix.numpy().astype(np.int32).tobytes())
for A in (T0,G,H_): f.write((c@A.float()).numpy().astype(np.float32).tobytes())
f.write(Zt.numpy().astype(np.float32).tobytes()); g=np.unique(np.r_[G1.numpy(),MN]); s1=np.interp(g,G1.numpy(),S1.numpy()); i,a=hat(torch.tensor(g)); a=a.double(); D=M.sum(0); ln=2*M[0,0,1:]
s1=s1+2/(n-2)*((1-a)**2*D[i+1,i+1]+2*a*(1-a)*D[i+1,i+2]+a*a*D[i+2,i+2]+(1-a)*ln[i]+a*ln[i+1]).numpy(); c0=C1+float(3*M[0,0,0]/((n-1)*(n-2)/2)); f.write(np.array([len(g)],np.int32).tobytes()); f.write(g.tobytes()); f.write(s1.tobytes()); f.write(np.array([c0]).tobytes()); f.close()
L=L.float(); C=sample(3000)[:1500]; v=(ker(C)+lin(C)).numpy(); np.savez(out+'.test.npz',C=C.numpy(),v=v)
import subprocess; C=-np.sort(-C.numpy(),1); o=np.array(subprocess.run(['box/bb15',out,'0','1','4','8','t'],input='\n'.join(' '.join('%.13f %.13f'%(x-1e-11,x+1e-11) for x in p) for p in C),capture_output=True,text=True).stdout.split(),float); e=(o-v)[o<1e8]; print('merged nodes %d; point bound minus Phi: min %.4f median %.4f max %.4f; largest Phi in the sample %.3f'%(m,e.min(),np.median(e),e.max(),v.max()))
