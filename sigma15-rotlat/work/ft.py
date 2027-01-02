"""ft.py SECONDS TAG [START.pt] : trains kernels L, far row t, credits th (1-M+N) and thinning la (far N in the bands >= 3) against near triangles and all far ones.
env ES: allowance per far side for the proof; FW: far target relative to the near one; LR; T0; TH."""
import sys,os,time,glob; SEC,TAG=float(sys.argv[1]),sys.argv[2]; START=sys.argv[3] if len(sys.argv)>3 else 'box/tab/cert-o31.pt'
E_=lambda k,d:float(os.environ.get(k,d)); ES,LR,T0,FW=E_('ES','.4'),E_('LR','.0003'),E_('T0','.05'),E_('FW','0'); os.environ.update(NODES='old',SLOSS='.5'); os.environ.setdefault('TH','8')
import numpy as np,torch; torch.set_num_threads(int(os.environ['TH'])); torch.set_flush_denormal(True)
d=torch.load(START,weights_only=False,map_location='cpu'); L=d['L'].float().clone().requires_grad_(); nodes=d['nodes'].double(); nn=nodes.numpy(); B=len(nodes); NM=L.shape[0]; W=B+1; modes=torch.arange(NM); C1=-22.821181
mask=torch.ones(NM,W); mask[1:,0]=0; mask[1:,B]=0
t=(d['t'].float() if 't' in d else torch.tensor(np.load('rotlat/tail.npy')).float()).clone().requires_grad_(); p=(d['p'].double() if 'p' in d else torch.cat([torch.full((12,),.1),torch.full((12,),.0)]).double()).clone().requires_grad_()
def hat(r): r=r.clamp(min=.001,max=56-1e-4); i=(torch.searchsorted(nodes,r.contiguous(),right=True)-1).clamp(0,B-2); return i,((r-nodes[i])/(nodes[i+1]-nodes[i])).float()
def cosk(R,k): x,y=(k+1)%3,(k+2)%3; return ((R[:,x]**2+R[:,y]**2-R[:,k]**2)/(2*R[:,x]*R[:,y])).clamp(-1,1)
class Near:
    def __init__(s,R,l): s.R,s.l=R,l; s.i,s.a=hat(R); s.cs=[torch.cos(torch.acos(cosk(R,k))[:,None]*modes).float() for k in range(3)]
    def ker(s,M,Mf,D0,D1,ln,j=None):
        i,a=(s.i,s.a) if j is None else (s.i[j],s.a[j]); o=2*((1-a)**2*D0[i]+2*a*(1-a)*D1[i]+a*a*D0[i+1]+(1-a)*ln[i]+a*ln[i+1]).sum(1)/13+3*M[0,0,0]/91+(s.l if j is None else s.l[j])
        for k in range(3):
            x,y=(k+1)%3,(k+2)%3; cs=s.cs[k] if j is None else s.cs[k][j]; ix,ax,iy,ay=i[:,x]+1,a[:,x,None],i[:,y]+1,a[:,y,None]; b=ix*W+iy
            K=(1-ax)*(1-ay)*Mf[b]+ax*(1-ay)*Mf[b+W]+(1-ax)*ay*Mf[b+1]+ax*ay*Mf[b+W+1]; o=o+2*(K*cs).sum(1)
        return o
def forms(L): Q=L*mask[:,:,None]; M=Q@Q.transpose(1,2); D=M.sum(0); return Q,M,(M,M.permute(1,2,0).reshape(-1,NM),D.diagonal()[1:],D.diagonal(1)[1:],2*M[0,0,1:])
# one-partner data
F=[np.load(f'/tmp/rl15/om_{k}.npz') for k in range(4)]; r=np.concatenate([f['r'] for f in F]); o=np.concatenate([f['o'] for f in F]); j=np.argsort(r); r,o=r[j],o[j]; A=torch.tensor(F[0]['A']); q=torch.tensor(np.load('q15.npz')['q'].reshape(-1,6)[6:].copy()); nr=r<=56
KN=-2*(q[:,3]+q[:,4]+q[:,5]); aM=-(q[:,1]+q[:,3]); bN=q[:,2]+q[:,4]+q[:,5]; w3=(torch.arange(12)<3).double()
def ip(z): return [torch.tensor(np.stack([np.interp(z,r[nr],o[nr][:,c,l]) for l in range(12)],1)) for c in (0,1)]
Mf_,Nf_=torch.tensor(o[~nr][:,0]),torch.tensor(o[~nr][:,1])
g=np.load('box/tab/g41/T.pt.side.npz'); import importlib; sys.path.insert(0,'box/tab'); sys.path.insert(0,'box'); import stab; x_,y_=stab.load(.5,c0=.001); SL=lambda z:torch.tensor(2/13*np.interp(z,x_,y_))
zs=np.unique(np.r_[np.geomspace(.001,.3,60),np.arange(.3,12,.01),np.arange(1.45,1.48,.001),np.arange(1.99,2.02,.0005),np.arange(1.43,1.545,.0025),np.arange(3.285,3.297,.0005),[1.9998,1.9999,1.99995,1.99998,1.9999999,2.0000001,2.0001,2.0002],np.arange(12,56,.04)]); sz=SL(zs); Mz,Nz=ip(zs); hz=hat(torch.tensor(zs))
import json
ONE=[np.load(f) for f in os.environ['ONE'].split(',')]; yt,zt,xt,l1=[torch.tensor(np.concatenate([a[k] for a in ONE])).double() for k in ('y','z','x','l1')]          # one_far3.py
_al=json.load(open('rotlat/data/allow.json')); TR=min(2*_al['t3']+_al['B'],2*_al['t2']+2*_al['B'])          # allow.py: J(z), E(z) constant on cells; elsewhere t3 etc.
def stp(c,z,d): z=np.asarray(z); r=np.full(len(z),-np.inf); [np.maximum.at(r,np.flatnonzero((z>=a-1e-9)&(z<=b+1e-9)),v) for a,b,v in c]; r[np.isinf(r)]=d; return r
JA=torch.tensor(np.minimum(stp(_al['J'],zs,TR),TR)); inw=torch.ones(len(zs),dtype=torch.bool); T2_=lambda q:torch.tensor(np.minimum(stp(_al['E'],q.numpy(),9),_al['t3'])-6.91)
Q0,M0,f0=forms(L.detach())
def nk(M,f,y,z,x):   # kernels of the near sides y, z of a triangle whose third side is far, and the constant
    R=torch.stack([y,z],1); i,a=hat(R); _,Mf,D0,D1,ln=f; o=2*((1-a)**2*D0[i]+2*a*(1-a)*D1[i]+a*a*D0[i+1]+(1-a)*ln[i]+a*ln[i+1]).sum(1)/13+3*M[0,0,0]/91
    u=((y*y+z*z-x*x)/(2*y*z)).clamp(-1,1); cs=torch.cos(torch.acos(u)[:,None]*modes).float(); ix,ax,iy,ay=i[:,0]+1,a[:,0,None],i[:,1]+1,a[:,1,None]; b=ix*W+iy
    return o+2*(((1-ax)*(1-ay)*Mf[b]+ax*(1-ay)*Mf[b+W]+(1-ax)*ay*Mf[b+1]+ax*ay*Mf[b+W+1])*cs).sum(1)
with torch.no_grad(): _v=torch.cat([l1[k:k+20000]+nk(M0,f0,yt[k:k+20000],zt[k:k+20000],xt[k:k+20000]).double() for k in range(0,len(l1),20000)])+2*((lambda r:(1-r[1][:,None])*Q0[0][r[0]+1]+r[1][:,None]*Q0[0][r[0]+2])(hat(yt))@t+(lambda r:(1-r[1][:,None])*Q0[0][r[0]+1]+r[1][:,None]*Q0[0][r[0]+2])(hat(zt))@t).double(); _v=_v+T2_(zt); _s=_v.argsort(descending=True)[:30000]; yt,zt,xt,l1=yt[_s],zt[_s],xt[_s],l1[_s]
hy,hz2=hat(yt),hat(zt); M1,N1=ip(yt.numpy()); M2,N2=ip(zt.numpy())
T2=T2_(zt)
JL=E_('JL','0')   # two-far triangles with z in WIN: limit of the joint average + JL (true sup of the oscillation about 1.3 + loss of the proof)
def cp(th): return torch.stack([(th-.5385).clamp(min=0),(th-.218)/2,(th-.0384)/3,th/4]).amax(0).clamp(min=0)
b3=1-w3
FO=E_('FARONLY','0'); SB=E_('SB','0')   # SB=1: flat bound Bmax of N N' everywhere; SB=2: also no pair credit in triangles with one far side
def MIN(a,b): return a*0+b if FO else torch.minimum(a,b)
def far(L,t,p):
    Q,M,f=forms(L); th=p[:12].clamp(0,1)*b3; la=p[12:].clamp(0,1)*b3+w3; c=cp(th); Q0=Q[0]; k0=Q0[0]; tt=(t@t+2*k0@t).double()
    row=lambda h:(1-h[1][:,None])*Q0[h[0]+1]+h[1][:,None]*Q0[h[0]+2]
    a=(A*th).sum(); u=lambda M_,N_:((M_-N_)*th+N_*c).sum(1); v=u(Mf_,Nf_*1)*0+((Mf_-Nf_)*th+Nf_*la*c).sum(1)
    S=2/13*(aM*Mf_-bN*la*Nf_).sum(1); Bnf=lambda N_:(KN*la*N_).sum(1); Bff=(KN*la*la*Nf_).sum(1); Bmax=(KN*la*Nf_).sum(1).max()*1.05; Bff0=Bff.min()
    if SB: Bnf=lambda N_:Bmax+0*N_.sum(1)
    s2=(S+v*(2/182+1/14)+.5*Bff).max()+ES; s3=(S+v*(2/182+2/14)+Bff).max()+ES; s1=(S+v*2/182).max()+ES
    D=M.sum(0); i,al=hz; al=al; lz=2*((1-al)**2*f[2][i]+2*al*(1-al)*f[3][i]+al*al*f[2][i+1]+(1-al)*f[4][i]+al*f[4][i+1])/13; C=C1+3*M[0,0,0]/91
    two=C+4*tt/13+lz+2*(t@t)+4*(row(hz)@t)+sz+2*s2-4*a/182+2*u(Mz,Nz)/14
    two=C+4*tt/13+lz+2*(t@t)+4*(row(hz)@t)+sz+JA
    three=C+6*tt/13+6*(t@t)+3*s3-6*a/182
    one=l1+nk(M,f,yt,zt,xt)+2*tt/13+2*((row(hy)+row(hz2))@t)+s1-2*a/182+(u(M1,N1)+u(M2,N2))/14+MIN(Bnf(N1),Bmax)+T2
    return two,three,one,f,M,(s1,s2,s3)

class Pool:          # every near triangle known; the active ones (with cosines) are chosen again from random parts
    def __init__(s):
        n=np.load('/tmp/rl15/all.npz'); s.R=torch.tensor(n['R']); s.l=torch.tensor(n['lin']).float(); s.N=len(s.l); s.hn=int(n['hn']) if 'hn' in n else 0; s.act=None; s.pos=0; s.perm=torch.randperm(s.N); s.keep=torch.zeros(0,dtype=torch.long)
    def look(s,f,M,n):          # the next n of the pool
        j=s.perm[s.pos:s.pos+n]; s.pos=(s.pos+n)%s.N; j=torch.cat([j,s.N-1-torch.randint(0,s.hn,(150000,))]) if s.hn else j; v=torch.cat([Near(s.R[k],s.l[k]).ker(M,*f[1:]) for k in j.split(100000)]); return j,v
    def refresh(s,f,M,n,cap):
        j,v=s.look(f,M,n); k=v.argsort(descending=True)[:cap//2]; j=j[k]
        if len(s.keep): vk=s.cur.ker(M,*f[1:]); w=vk.argsort(descending=True)[:cap*2//3]; j=torch.unique(torch.cat([j,s.keep[w]]))
        s.keep=j; s.cur=Near(s.R[j],s.l[j]); return v.max().item()
if __name__=='__main__':
    P=Pool(); N=P.N; LP=E_('LP','.01'); opt=torch.optim.Adam([{'params':[L],'lr':LR},{'params':[t],'lr':10*LR},{'params':[p],'lr':LP}],betas=(.9,.98)); t0=time.time(); it=0; hist=[]; print('pool',N)
    while (fr:=(time.time()-t0)/SEC)<1:
        for k,z in enumerate((LR,10*LR,LP)): opt.param_groups[k]['lr']=z*.05**fr
        T=T0*(.3)**fr
        if it%20==0:
            with torch.no_grad():
                two,three,one,f,M,s=far(L,t,p); hist.append(P.refresh(f,M,int(E_('LOOK','600000')),int(E_('ACT','60000')))); v=P.cur.ker(M,*f[1:])
                if it%100==0: print('%4.0fs it %d near %.3f (fresh %.3f, act %d) | two %.3f at %.3f three %.3f one %.3f at (%.2f %.2f) | S %s th %s la %s'%(time.time()-t0,it,v.max(),max(hist[-5:]),len(v),two.max(),zs[two.argmax()],three,one.max(),yt[one.argmax()],zt[one.argmax()],[round(x.item(),2) for x in s],p[3:8].detach().numpy().round(2),p[15:20].detach().numpy().round(2)),flush=True); torch.save({'L':(L*mask[:,:,None]).detach(),'nodes':nodes,'q':d['q'],'t':t.detach(),'p':p.detach()},f'/tmp/rl15/{TAG}.pt')
        two,three,one,f,M,_=far(L,t,p); v=torch.cat([P.cur.ker(M,*f[1:]).double(),two+FW,three[None]+FW,one+FW]); l=T*torch.logsumexp(v/T,0); opt.zero_grad(); l.backward(); opt.step(); p.data.clamp_(0,1); it+=1
        if E_('P0','0'): p.data.zero_()
    with torch.no_grad():
        two,three,one,f,M,s=far(L,t,p); m=max(P.look(f,M,600000)[1].max().item() for _ in range(6)); print('Bmax',(KN*Nf_).sum(1).max().item()*0+((KN*w3*Nf_).sum(1).max().item())); print('end %d: near over 3.6M: %.3f, two %.3f three %.3f one %.3f'%(it,m,two.max(),three,one.max()))
