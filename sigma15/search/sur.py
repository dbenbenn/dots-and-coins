"""sur.py QFILE SECONDS START.pt [SURSTART.pt]: triangle certificate for n = 15 with a smooth upper bound T(r,s,theta) of the pair term -v(r,s,theta):
T = sum_{m<MT} phi(r)' S_m phi(s) cos(m theta), S_m symmetric, not semidefinite; phi = hat functions.  -G <= sum over triangles of Phi_T, if T >= -v.
Minimizes max Phi_T + 3 max(-v - T).  What T loses against -v is the price of a cheap triangle check."""
import sys; MT=int(__import__('os').environ.get('MT','48')); sur=sys.argv[4] if len(sys.argv)>4 else None; sys.argv=['tp3.py','15',sys.argv[1],sys.argv[2],sys.argv[3]]
src=open('tp3.py').read().split("if __name__")[0]; exec(src)
C2=ctypes.CDLL(H+'/cnt.so'); qf=q.copy(); qf[[i for i,v in enumerate(lp.LV) if v[0]!='hi'] if hasattr(lp,'LV') else []]=0
def pv(R): R=np.ascontiguousarray(R,float); o=np.zeros(len(R)); C2.pairval(len(R),P(R),P(np.ascontiguousarray(qf,np.float32)),P(o)); return o
def angs(C): C=C.numpy(); o=[]; 
def corner(C):
    """(3m,3): r, s, theta at the three corners"""
    o=[]
    for k in range(3): x,y=(k+1)%3,(k+2)%3; c=((C[:,x]**2+C[:,y]**2-C[:,k]**2)/(2*C[:,x]*C[:,y]).clamp(min=1e-9)).clamp(-1,1); o.append(torch.stack([C[:,x],C[:,y],torch.acos(c)],1))
    return torch.cat(o)
def lin(C): return base(C)+torch.tensor(pv(corner(C).numpy())).reshape(3,-1).sum(0)      # Phi without the pair terms (functions of one distance)
NS=torch.tensor(np.unique(np.round(np.r_[0,.005,.01,.02,.03,.045,.06,.08,np.arange(.1,.5,.03),np.arange(.5,1.7,.06),np.arange(1.7,1.96,.03),1.98,1.995,2,2.005,2.02,2.04,np.arange(2.07,2.3,.04),np.arange(2.3,3.3,.07),np.arange(3.3,4.2,.05),np.arange(4.2,6.2,.1),np.arange(6.2,10.1,.2)],4))); BS=len(NS); print('nodes of T',BS)
def hatS(r): r=r.clamp(max=float(NS[-1])-1e-6); i=(torch.searchsorted(NS,r.contiguous(),right=True)-1).clamp(0,BS-2); return i,(r-NS[i])/(NS[i+1]-NS[i])
S0=torch.zeros(MT,BS,BS); 
if sur: d=torch.load(sur,weights_only=False)['S']; S0[:min(MT,len(d))]=d[:MT]
S0.requires_grad_(); mt=torch.arange(MT)
def Tv(R):
    Q=(S0+S0.transpose(1,2))/2; i,a=hatS(R[:,0]); j,b=hatS(R[:,1]); cs=torch.cos(R[:,2:3]*mt); t=lambda p,r:(Q[:,p,r].T*cs).sum(1); return (1-a)*(1-b)*t(i,j)+a*(1-b)*t(i+1,j)+(1-a)*b*t(i,j+1)+a*b*t(i+1,j+1)
def PhiT(C,g): return ker(C)+g+Tv(corner(C)).reshape(3,-1).sum(0)
def climbT(C,g,k):
    v=PhiT(C,g)
    for _ in range(k):
        h=10**(-1-3*torch.rand(len(C),1)); D=(C+h*torch.randn_like(C)*(torch.rand_like(C)<.6)).clamp(min=1.1e-3); D=torch.where(ok(D)[:,None],D,C); gd=lin(D); w=PhiT(D,gd); m=w>v; C=torch.where(m[:,None],D,C); g=torch.where(m,gd,g); v=torch.maximum(v,w)
    return C,g
vio=lambda R,v:-v-Tv(R)
def climbR(R,v,k):
    e=vio(R,v)
    for _ in range(k):
        h=10**(-1-3*torch.rand(len(R),1)); D=R+h*torch.randn_like(R)*(torch.rand_like(R)<.6); D[:,:2]=D[:,:2].clamp(min=1.1e-3); D[:,2]=D[:,2].abs(); D[:,2]=torch.where(D[:,2]>np.pi,2*np.pi-D[:,2],D[:,2]); vd=torch.tensor(pv(D.numpy())); w=vio(D,vd); m=w>e; R=torch.where(m[:,None],D,R); v=torch.where(m,vd,v); e=torch.maximum(e,w)
    return R,v
def sampR(N): C=sample(N//2); R=corner(C); R=R[torch.randperm(len(R))[:N//2]]; r=sample(N//2)[:,:2]; return torch.cat([R,torch.cat([r,torch.rand(len(r),1)*np.pi],1)])
setup(S); C2.setup(S,len(lp.LV),*[P(x) for x in (lambda:None,)][:0]) if False else None
setup.__globals__['lib']=C2; setup(S); setup.__globals__['lib']=ctypes.CDLL(H+'/q.so'); setup(S); qf[[i for i,v in enumerate(lp.LV) if v[0]!='hi']]=0
if not sur:   # start: cosine coefficients of -v at pairs of nodes, smoothed
    TH=256; th=(np.arange(TH)+.5)/TH*np.pi; nd=NS.numpy().clip(2e-3); I,J=np.tril_indices(BS); R=np.stack([np.repeat(nd[I],TH),np.repeat(nd[J],TH),np.tile(th,len(I))],1); v0=-pv(R).reshape(len(I),TH)
    c=v0@np.cos(np.outer(th,np.arange(MT)))*2/TH; c[:,0]/=2; c*=(1-(np.arange(MT)/MT)**2)
    with torch.no_grad(): S0[:,I,J]=torch.tensor(c.T.copy()); S0[:,J,I]=torch.tensor(c.T.copy())
tag=os.environ.get('TAG','sur'); opt=torch.optim.Adam([{'params':[L],'k':.006},{'params':[S0],'k':float(os.environ.get('LS','.02'))}])
C=sample(30000); g=lin(C); R=sampR(40000); v=torch.tensor(pv(R.numpy())); t0=time.time(); it=0; T0=float(os.environ.get('T0','1.5' if not sur else '.3')); print('start: violation max %.2f, mean gap %.2f'%(vio(R,v).max().item(),-vio(R,v).mean().item()),'pair term range',v.min().item(),v.max().item(),flush=True)
while time.time()-t0<secs:
    fr=(time.time()-t0)/secs; T=T0*(.05/T0)**fr
    for p in opt.param_groups: p['lr']=p['k']*(.03)**fr
    if it%20==0:
        with torch.no_grad():
            A=sample(20000); a=lin(A); j=PhiT(A,a).argsort(descending=True)[:2000]; A,a=climbT(A[j],a[j],4); j=PhiT(C,g).argsort(descending=True)[:2000]; Y,y=climbT(C[j],g[j],3)
            C=torch.cat([C,A,Y]); g=torch.cat([g,a,y]); w=PhiT(C,g); j=w.argsort(descending=True); r=j[14000:]; j=torch.cat([j[:14000],r[torch.randperm(len(r))[:8000]]]); mx=w[j[0]].item(); C,g=C[j],g[j]
            A=sampR(30000); a=torch.tensor(pv(A.numpy())); j=vio(A,a).argsort(descending=True)[:3000]; A,a=climbR(A[j],a[j],4); j=vio(R,v).argsort(descending=True)[:3000]; Y,y=climbR(R[j],v[j],3)
            R=torch.cat([R,A,Y]); v=torch.cat([v,a,y]); w=vio(R,v); j=w.argsort(descending=True); r=j[24000:]; j=torch.cat([j[:24000],r[torch.randperm(len(r))[:12000]]]); mv=w[j[0]].item(); R,v=R[j],v[j]
        if it%200==0: print('%5.0fs it %d T %.3f max Phi %.3f max violation %.3f => bound on -G %.0f  worst %s | %s'%(time.time()-t0,it,T,mx,mv,(mx+3*mv)*tri,C[0].numpy().round(3),R[0].numpy().round(3)),flush=True); torch.save({'L':L.detach(),'S':S0.detach(),'q':q,'mx':mx,'mv':mv},tag+'.pt')
    l=T*torch.logsumexp(PhiT(C,g)/T,0)+3*T/3*torch.logsumexp(vio(R,v)/(T/3),0); opt.zero_grad(); l.backward(); opt.step(); it+=1
