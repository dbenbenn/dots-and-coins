"""train2.py T.pt START.pt SECONDS TAG : triangle certificate against the smooth bound T, all from tables. Extra kernel nodes at the kinks (exact warm start). Env: TH threads, T0, LR, POOL, NODES=old|new, HARD=file.npz with sides C."""
import sys,os,time; sys.path.insert(0,'box'); import numpy as np,torch,phi; from phi import n,tri
torch.set_flush_denormal(True); torch.set_num_threads(int(os.environ.get('TH','10'))); torch.set_default_dtype(torch.float32); torch.manual_seed(int(time.time())); Tf,st,secs,tag=sys.argv[1],sys.argv[2],float(sys.argv[3]),sys.argv[4]; NM=int(os.environ.get('NM','0'))          # number of angle modes of the kernels; 0: as in the start
LL=sorted({round((i*i+i*j+j*j)**.5*2,9) for i in range(7) for j in range(7)}); SP=sorted({round(abs(l+e),7) for l in LL for e in (-2,2) if .3<abs(l+e)<10.2}); CUT=[float(x) for x in os.environ.get('CUT','').split(',') if x]
d=torch.load(Tf,weights_only=False); NS=d['NS']; BS=len(NS); ZB=d['Z'].shape[2]
cache=Tf+'.side.npz'
if not os.path.exists(cache): g=phi.grid(NS,SP); np.savez(cache,g=g,s=phi.one_side(g),c=phi.c1())
z=np.load(cache); G1=torch.tensor(z['g']); S1=torch.tensor(z['s']).float(); C1=float(z['c'])+6/13*float(os.environ.get('SLOSS','0'))          # loss of the one-partner bound: 2/13 per side
def sloss(r):          # loss of the one-partner bound beyond SLOSS (sigma15-native, lean/RESUME.md, 28 December): just above 2, 2 sqrt 3, 4, below .007, and beyond 28; SVAR=0: none
    o=np.maximum(0,1.6*(np.maximum(r,1e-4)/.001)**-.61-.5)+.4*np.clip((r-28)/20,0,1)          # beyond 28: rounding of the cosines
    for c_ in (2,12**.5,4): o=o+np.where(r>=c_-.002,.4*np.clip((c_+.12-r)/.11,0,1),0)
    return o
if os.environ.get('SCSV','1')=='1' and float(os.environ.get('SLOSS','0'))>0:          # S = Lean's own values with all losses (box/tab/stab.py, lean/native/one/S.csv); the constant without SLOSS. SCSV=0: the old table + sloss
    sys.path.insert(0,'box/tab'); import stab; x_,y_=stab.load(.5,c0=float(NS[0])); G1=torch.tensor(x_[1:]); S1=2/13*torch.tensor(y_[1:]).float(); C1=float(z['c'])
elif os.environ.get('SVAR','1')=='1' and float(os.environ.get('SLOSS','0'))>0: S1=S1+2/13*torch.tensor(sloss(z['g'])).float()
NTH=1024
if 'TT' in d: TT=d['TT'].float()          # values at the angles pi k / 1024, linear between them (box/tab/mkT.py)
else:
    Qm=d['Q'].float(); MT=Qm.shape[2]; TT=torch.zeros(BS,BS,NTH+1); cs=torch.cos(torch.arange(NTH+1)*np.pi/NTH*torch.arange(MT)[:,None]).float()
    for i in range(BS): TT[i]=Qm[i]@cs
SX,SM,SZ=[d[k] for k in ('SX','SM','SZ')] if 'SX' in d else (None,)*3; Zt=d['Z'].float(); ZE=d['ZE'] if 'ZE' in d else np.arange(ZB+1)*(1024//ZB); zix=torch.tensor(np.searchsorted(ZE,np.arange(1024),'right')-1); NT=torch.tensor(NS)
c=torch.load(st,weights_only=False); L0=c['L'].float(); NM=max(NM,len(L0)); L0=torch.cat([L0,.003*torch.randn(NM-len(L0),*L0.shape[1:])]); on=c['nodes'].double() if 'nodes' in c else torch.tensor([0,.03,.06,.1,.14,.18,.22,.26,.3,.35,.42,.5,.65,.8,1,1.2,1.4,1.55,1.7,1.8,1.88,1.94,1.97,1.985,1.995,2.,2.005,2.012,2.02,2.03,2.045,2.07,2.12,2.25,2.45,2.7,3,3.25,3.46,3.65,3.85,4,4.15,4.5,5,5.5,6,7,8.,10.]).double()
nn=on.numpy()
if os.environ.get('NODES','new')=='new' and 'nodes' not in c: nn=np.unique(np.r_[nn,.003,.012,.02,1.44,1.464,1.49,3.27,3.2915,3.31,3.42,3.5,3.95,3.98,3.994,4.006,4.02,4.05,4.93,5.21,5.44,5.464,5.49,5.98,6.02,6.5,7.3,9,12,14,18,24,32,42,56])
if os.environ.get('NODES')=='far': nn=np.unique(np.r_[nn,12,14,18,24,32,42,56])
if os.environ.get('NODES')=='latt': nn=np.unique(np.r_[nn,3.44,3.4641016,3.485,5.1,5.25,5.28,5.2915026,5.303,5.33,5.75,5.92,6.08,6.8,6.9,6.9282032,6.955,7.1,7.2111026,7.24,7.6,7.95,8.05,8.4,12,14,18,24,32,42,56])
if os.environ.get('NODES')=='more': nn=np.unique(np.r_[nn,.001,.006,.045,.08,.12,.16,.2,.24,.28,.38,.46,.57,.72,.9,1.1,1.3,1.62,2.18,2.35,2.57,2.85,3.12,3.38,3.58,3.75,3.9,4.1,4.3,4.7,5.38,5.62,6.25,7.05,7.4,7.8,8.2,8.7,9.5,10.5,11,11.5,13,15,16,17,19,20,22,26,28,30,35,38,46,51])
nn=np.unique(np.r_[nn,[c_+e_ for c_ in CUT for e_ in (-.6,-.15,-.02,.02,.15,.6)]]) if CUT and 'nodes' in c and os.environ.get('NODES')=='cut' else nn
nodes=torch.tensor(nn).double(); B=len(nodes); rm=float(nodes[-1])-1e-4
RMIN=1e-6          # shortest side of the samples: tables and kernels are constant below NS[0], the angles are those of the triangle
def hat(r,nd=nodes): r=r.clamp(min=float(NS[0]),max=float(nd[-1])-1e-4); i=(torch.searchsorted(nd,r.contiguous(),right=True)-1).clamp(0,len(nd)-2); return i,((r-nd[i])/(nd[i+1]-nd[i])).float()
i,a=hat(nodes,on); i[-1]=len(on)-2; a[-1]=1; Ph=torch.zeros(B+1,len(on)+1); Ph[0,0]=1; Ph[torch.arange(B)+1,i+1]=1-a; Ph[torch.arange(B)+1,i+2]+=a; Lm=L0*1.; m0=torch.ones(NM,len(on)+1); m0[1:,0]=0; m0[1:,-1]=0; L=torch.einsum('ip,mpk->mik',Ph,Lm*m0[:,:,None])
L=torch.cat([L,torch.zeros(NM,B+1,max(0,min(0 if L.shape[2]>=100 else 8,B+1-L.shape[2])))],2); L[:,:,L0.shape[2]:]=.01*torch.randn(L[:,:,L0.shape[2]:].shape); L.requires_grad_(); mask=torch.ones(NM,B+1); mask[1:,0]=0; mask[1:,B]=0; modes=torch.arange(NM)
def corners(R):
    o=[]
    for k in range(3): x,y=(k+1)%3,(k+2)%3; o.append((x,y,((R[:,x]**2+R[:,y]**2-R[:,k]**2)/(2*R[:,x]*R[:,y])).clamp(-1,1)))
    return o
def rz(i,j,a,b,k):   # raise of the T cell, or of its part (box/tab/state.py)
    z=Zt[i,j,k]
    if SX is None: return z
    w=(SM[i,j]>1).nonzero()[:,0]
    if len(w):
        i,j,a,b,k=i[w],j[w],a[w],b[w],k[w]; m=SM[i,j].long(); sw=i<j; a,b=torch.where(sw,b,a),torch.where(sw,a,b); p=lambda x:torch.minimum((x*m).long().clamp(min=0),m-1); z=z.clone(); z[w]=SZ[SX[i,j].long()+p(a)*m+p(b),k].float()
    return z
def lin(R):   # all but the kernels
    j=(torch.searchsorted(G1,R.contiguous(),right=True)-1).clamp(0,len(G1)-2); a=((R-G1[j])/(G1[j+1]-G1[j])).clamp(min=0).float(); out=C1+((1-a)*S1[j]+a*S1[j+1]).sum(1)
    r=R.clamp(min=float(NS[0]),max=float(NS[-1])-1e-6); i=(torch.searchsorted(NT,r.contiguous(),right=True)-1).clamp(0,BS-2); a=((r-NT[i])/(NT[i+1]-NT[i])).float()
    for x,y,u in corners(R):
        t=torch.acos(u)/np.pi; h=t*NTH; k=h.long().clamp(0,NTH-1); f=(h-k).float(); ix,iy,ax,ay=i[:,x],i[:,y],a[:,x],a[:,y]
        v=lambda p,q:(1-f)*TT[p,q,k]+f*TT[p,q,k+1]
        out=out+(1-ax)*(1-ay)*v(ix,iy)+ax*(1-ay)*v(ix+1,iy)+(1-ax)*ay*v(ix,iy+1)+ax*ay*v(ix+1,iy+1)+rz(ix,iy,ax,ay,zix[k])
    return out
def ker(R,M=None):
    if M is None: Q=L*mask[:,:,None]; M=Q@Q.transpose(1,2)
    Mf=M.permute(1,2,0).reshape(-1,NM); W=B+1; i,a=hat(R); D=M.sum(0); ln=2*M[0,0,1:]; D0=D.diagonal()[1:]; D1=D.diagonal(1)[1:]
    out=2*((1-a)**2*D0[i]+2*a*(1-a)*D1[i]+a*a*D0[i+1]+(1-a)*ln[i]+a*ln[i+1]).sum(1)/(n-2)+3*M[0,0,0]/((n-1)*(n-2)/2)
    for x,y,u in corners(R):
        cs=torch.cos(torch.acos(u)[:,None]*modes).float(); ix,ax,iy,ay=i[:,x]+1,a[:,x,None],i[:,y]+1,a[:,y,None]; b=ix*W+iy
        K=(1-ax)*(1-ay)*Mf[b]+ax*(1-ay)*Mf[b+W]+(1-ax)*ay*Mf[b+1]+ax*ay*Mf[b+W+1]; out=out+2*(K*cs).sum(1)
    return out
rd=torch.rand; sp=torch.tensor(np.r_[SP,LL[1:12],.02,.05,CUT*8]).double()
def ok(C): s=C.sort(1).values; return (s[:,2]<=s[:,0]+s[:,1]+1e-12)&(s[:,0]>=RMIN*.999)&(s[:,2]<=56)
def side(N): u=rd(N); r=rd(N).double(); return torch.where(u<.15,2+.05*(r-.5),torch.where(u<.2,2+1e-6+.002*r,torch.where(u<.27,10**(-3+2.7*r),torch.where(u<.3,10**(-6+3*r),torch.where(u<.45,.5*r,torch.where(u<.75,4.5*r,torch.where(u<.85,14*r,torch.where(u<.87,56*r,nodes[(r*B).long()])))))))).clamp(min=RMIN)
def third(a,b): return torch.sqrt((a*a+b*b-2*a*b*torch.cos(rd(len(a)).double()*np.pi)).clamp(min=RMIN**2))
def sample(N):
    a,b=side(N),side(N); c=torch.where(rd(N)<.5,side(N),third(a,b)); t=rd(N); b=torch.where(t<.15,a,b); c=torch.where(t<.05,a,c); C=torch.stack([a,b,torch.maximum(torch.minimum(c,a+b),(a-b).abs()).clamp(min=RMIN)],1)
    m=rd(N)<.35; k=sp[torch.randint(len(sp),(N,3))]+10**(-1-4*rd(N,3).double())*torch.randn(N,3).sign(); keep=rd(N,3)<.75; C=torch.where(m[:,None]&keep,k,C); f=m&(rd(N)<.5); C[:,2]=torch.where(f,third(C[:,0],C[:,1]),C[:,2]); h=rd(N)<.12; l=10**(-.7+2.4*rd(N).double()); k=sp[torch.randint(len(sp),(N,))]+10**(-1-4*rd(N).double())*torch.randn(N).sign(); e=torch.minimum(k.abs(),l)*(2*rd(N).double()-1)*(rd(N)<.6); iso=torch.stack([l.clamp(max=55),(l+e).clamp(1e-3,55.9),k.clamp(min=1e-3)],1); C=torch.where(h[:,None],iso,C)
    k_=N//3; w=rd(k_)          # flat triangles a = b + c (exactly, or up to 1e-6 .. .1), sides of all sizes: the branch and bound found them missing
    e=lambda:torch.where(rd(k_)<.6,2+52*rd(k_).double(),torch.where(rd(k_)<.5,10**(-3+4.7*rd(k_).double()),sp[torch.randint(len(sp),(k_,))]+10**(-1-4*rd(k_).double())*torch.randn(k_).sign())); b_,c_=e(),e(); a_=b_+c_-torch.where(w<.4,torch.zeros(k_).double(),10**(-6+5*rd(k_).double())*c_.clamp(max=1)); C=torch.cat([C,torch.stack([a_,b_,c_],1)])
    return C[ok(C)]
def climb(C,k,M):
    v=ker(C,M)+lin(C)
    for _ in range(k):
        h=C.clamp(max=1)*10**(-.7-4*rd(len(C),1).double()); D=(C+h*torch.randn_like(C)*(rd(C.shape)<.6)).clamp(min=RMIN); D=torch.where(ok(D)[:,None],D,C); w=ker(D,M)+lin(D); m=w>v; C=torch.where(m[:,None],D,C); v=torch.where(m,w,v)
    return C,v
NP=int(os.environ.get('POOL','24000'))
if __name__=='__main__':
    print('nodes',B,'columns',L.shape[2],'constant %.3f'%C1); H=[np.load(f)['C'] for f in os.environ.get('HARD','cert/stress5.npz').split(',') if f]; C=torch.cat([sample(60000)]+[torch.tensor(h).double() for h in H]); C=C[ok(C)]; opt=torch.optim.Adam([L],betas=(.9,.99)); t0=time.time(); it=0; T0=float(os.environ.get('T0','.3')); T1=float(os.environ.get('T1','.05')); lr0=float(os.environ.get('LR','.003')); worst=[]; hard=C[:0]
    while (fr:=(time.time()-t0)/secs)<1:
        T=T0*(T1/T0)**fr; opt.param_groups[0]['lr']=lr0*(.03)**fr
        if it%20==0:
            with torch.no_grad():
                Q=L*mask[:,:,None]; M=Q@Q.transpose(1,2); A=sample(60000); a=ker(A,M)+lin(A); A=A[a.argsort(descending=True)[:3000]]; A,a=climb(A,8,M); w=a.max().item(); v=ker(C,M)+lin(C); j=v.argsort(descending=True); Y,y=climb(C[j[:3000]],3,M); C=torch.cat([C,A,Y]); v=torch.cat([v,a,y]); j=v.argsort(descending=True); r=j[NP*2//3:]; j=torch.cat([j[:NP*2//3],r[torch.randperm(len(r))[:NP//3]]]); mx=v[j[0]].item(); C=C[j]; g=lin(C); worst.append(mx)
            if it%400==0: print('%5.0fs it %d T %.3f max Phi %.3f (fresh %.3f, mean of last 20: %.3f) bound on -G %.0f worst %s'%(time.time()-t0,it,T,mx,w,np.mean(worst[-20:]),mx*tri,C[0].numpy().round(4)),flush=True); torch.save({'L':(L*mask[:,:,None]).detach(),'nodes':nodes,'q':c['q'],'mx':mx},tag+'.pt'); np.savez(tag+'.hard.npz',C=C.numpy())
        v=ker(C)+g; l=T*torch.logsumexp(v/T,0); opt.zero_grad(); l.backward(); opt.step(); it+=1
    print('end: %d iterations'%it)
