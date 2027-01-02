"""one_far3.py CERT OUT.npz [HARD.npz ..]: pool of triangles with one far side, hard for CERT (its own far row t), with everything that does not depend on the certificate (l1 = C1 + S(y) + S(z) + T(y,z)). One far side, case (b): x > 56 far, y, z <= 56 near, y + z >= x: largest Phi with S_far, table T(y,z), tail t (rotlat/tail.npy), on a random sample + climb"""
import sys,os; A=sys.argv; SF=6.91; BF=.77; os.environ.update(NODES='old',SLOSS='.5',TH='4')
sys.argv=['x','box/tab/g41/T.pt',A[1],'0','x']; exec(open('box/train2.py').read().split("if __name__=='__main__'")[0])
Q=(L*mask[:,:,None]).detach(); M=Q@Q.transpose(1,2); t=torch.load(A[1],weights_only=False)['t'].float(); k0=Q[0,0]; import json; _al=json.load(open('rotlat/data/allow.json'))
def stp(c,z,d): z=np.asarray(z); r=np.full(len(z),-np.inf); [np.maximum.at(r,np.flatnonzero((z>=a-1e-9)&(z<=b+1e-9)),v) for a,b,v in c]; r[np.isinf(r)]=d; return r
C0=C1+3*M[0,0,0]/91; print('C0',C0.item())
def phi(y,z,x):
    R=torch.stack([y,z],1); i,a=hat(R); f=lambda s:(1-a[:,s,None])*Q[0,i[:,s]+1]+a[:,s,None]*Q[0,i[:,s]+2]; fy,fz=f(0),f(1)
    D=M.sum(0); D0=D.diagonal()[1:]; D1=D.diagonal(1)[1:]; ln=2*M[0,0,1:]; o=2*((1-a)**2*D0[i]+2*a*(1-a)*D1[i]+a*a*D0[i+1]+(1-a)*ln[i]+a*ln[i+1]).sum(1)/13+2*(t@t+2*k0@t)/13+C0+2*(fy@t+fz@t)+SF+2*BF
    j=(torch.searchsorted(G1,R.contiguous(),right=True)-1).clamp(0,len(G1)-2); b=((R-G1[j])/(G1[j+1]-G1[j])).clamp(min=0).float(); o=o+((1-b)*S1[j]+b*S1[j+1]).sum(1)
    u=((y*y+z*z-x*x)/(2*y*z)).clamp(-1,1); W=B+1; Mf=M.permute(1,2,0).reshape(-1,NM); cs=torch.cos(torch.acos(u)[:,None]*modes).float(); ix,ax,iy,ay=i[:,0]+1,a[:,0,None],i[:,1]+1,a[:,1,None]; q=ix*W+iy
    K=(1-ax)*(1-ay)*Mf[q]+ax*(1-ay)*Mf[q+W]+(1-ax)*ay*Mf[q+1]+ax*ay*Mf[q+W+1]; o=o+2*(K*cs).sum(1)
    r=R.clamp(min=float(NS[0]),max=float(NS[-1])-1e-6); i=(torch.searchsorted(NT,r.contiguous(),right=True)-1).clamp(0,BS-2); a=((r-NT[i])/(NT[i+1]-NT[i])).float(); h=torch.acos(u)/np.pi*NTH; k=h.long().clamp(0,NTH-1); f_=(h-k).float(); ix,iy,ax,ay=i[:,0],i[:,1],a[:,0],a[:,1]; v=lambda p,q:(1-f_)*TT[p,q,k]+f_*TT[p,q,k+1]; T=(1-ax)*(1-ay)*v(ix,iy)+ax*(1-ay)*v(ix+1,iy)+(1-ax)*ay*v(ix,iy+1)+ax*ay*v(ix+1,iy+1)+rz(ix,iy,ax,ay,zix[k]); ex=torch.tensor(np.minimum(stp(_al['E'],z.numpy(),9),_al['t3'])).float()-SF-BF; sl=((1-b)*S1[j]+b*S1[j+1]).sum(1); return o+T+ex,C1+sl+T
if __name__=='__main__':
    O=[]; H=[np.load(f) for f in A[3:]]
    for rep in range(3):
        N=300000; z=torch.where(rd(N)<.5,56*rd(N).double(),10**(-3+4.7*rd(N).double())); e=rd(N)<.3; z=torch.where(e,torch.tensor([1.464,2.,2.0005,1.9995,3.4641,4.])[torch.randint(0,6,(N,))]+.01*(rd(N).double()-.5),z).clamp(1e-3,56); y=torch.maximum(56-z*rd(N).double(),torch.tensor(28.)); x=56+(y+z-56).clamp(min=0)*rd(N).double(); w=(y+z>56)&(z<=y); y,z,x=y[w],z[w],x[w]
        if rep==0 and H: y,z,x=[torch.cat([p]+[torch.tensor(h[k]).double() for h in H]) for p,k in ((y,'y'),(z,'z'),(x,'x'))]; x=torch.minimum(x,y+z)
        v,T=phi(y,z,x); O.append((y,z,x,v,T))
        for it in range(24):
            s_=10**(-3.5*rd(len(y),1).double()); d=s_*torch.randn(len(y),2); Y=(y+d[:,0]).clamp(28,56); Z=(z+d[:,1]*z.clamp(max=1)).clamp(1e-3,56); Z=torch.minimum(Z,Y); X=torch.minimum(torch.maximum(x+s_[:,0]*torch.randn(len(y)),torch.tensor(56.)),Y+Z); g_=(Y+Z>56); nv,nT=phi(Y,Z,X); m=g_&(nv>v); y,z,x,v,T=[torch.where(m,p,q) for p,q in ((Y,y),(Z,z),(X,x),(nv,v),(nT,T))]
            if it%8==7: O.append((y,z,x,v,T))
    if H:          # places of the last cell check (made with CERT itself): the loss of the cell over the point is added
        h=H[-1]; y,z,x=[torch.tensor(h[k]).double() for k in 'yzx']; x=torch.minimum(x,y+z); v,T=phi(y,z,x); e=(torch.tensor(h['v']).float()-v).clamp(0,1.5); print('loss of cells: median %.3f, largest %.3f; first'%(e.median(),e.max()),e[:3].tolist()); O.append((y,z,x,v+e,T+e))
    y,z,x,v,T=[torch.cat([o[k] for o in O]) for k in range(5)]; m=v>v.max()-7; y,z,x,v,T=[q_[m] for q_ in (y,z,x,v,T)]
    key=torch.stack([(y*40).round(),(z.clamp(min=.05)*100).round(),(torch.acos(((y*y+z*z-x*x)/(2*y*z)).clamp(-1,1))*60).round()],1); o=v.argsort(descending=True); _,fi=np.unique(key[o].numpy(),axis=0,return_index=True); best=o[torch.tensor(np.sort(fi)[:120000])]          # the worst point of every key (index_put with repeated places does not keep the last one)
    np.savez(A[2],y=y[best].numpy(),z=z[best].numpy(),x=x[best].numpy(),l1=T[best].numpy()); j=v.argsort(descending=True)[:1]; print(len(best),'largest %.3f'%v.max(),[float(q_[j]) for q_ in (y,z,x)])
