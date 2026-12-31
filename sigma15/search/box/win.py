"""buildR.py OUT.pt : smooth bound T that part C can certify, with parameters by region (see README). U(r_i, s_j, theta) = -v + losses on part C's grid; T >= U at every grid node.
Regions: small distances: sub-bands and more bins; beyond 9: 2048 rotation cells; nearly equal distances (|r-s| < .2) and small angles: much finer tiles, minimum of both bounds. Raise in angle bins graded towards 0 (ZE)."""
import sys,os,time; sys.path.insert(0,'box'); import numpy as np,torch,ctypes; from fastv import D_,P,q12
torch.set_num_threads(int(os.environ.get('TH','14'))); out=sys.argv[1]; MT=128; NG=512; RS=ctypes.CDLL('./box/reset2.so'); old=torch.load('T33.pt',weights_only=False); NS=old['NS']; NS=np.r_[NS[NS<9.99],np.arange(10,14,.15),np.arange(14,56,.25),56.]; k_=[abs(l+e) for l in sorted({(i*i+i*j+j*j)**.5*2 for i in range(4) for j in range(4)}) for e in (-2,2)]; LT=np.array([2,3.4641016,4,5.2915026,6,6.9282032,7.2111026,8,8.7177979]); NS=np.r_[NS,[l+e for l in LT for e in (-.05,-.02,-.006,0,.006,.02,.05)]]; NS=np.unique(NS.round(7)); NS=NS[np.r_[True,np.diff(NS)>1e-8]]; BS=len(NS); f32=np.float32; t0=time.time(); log=lambda *a:print('%4.0fs'%(time.time()-t0),*a,flush=True)
ZE=np.r_[0,1,2,3,4,6,8,12,16,24,32,48,64,np.arange(96,1025,32)]; ZB=len(ZE)-1          # angle bins in units pi/1024
def step(r):
    e=abs(LT-r).min(); c=.004 if e<.03 else .008 if e<.08 else 9
    return min(c,step0(r))
def step0(r): return max(2e-4,.0216*r) if r<.3 else min(.0054*r,.016) if r<9 else .025 if r<14 else .036
g=[];cl=[]
for i in range(BS-1): w=NS[i+1]-NS[i]; k=max(1,int(np.ceil(w/step((NS[i]+NS[i+1])/2)-1e-9))); g+=list(NS[i]+w*np.arange(k)/k); cl+=[i]*k
g.append(NS[-1]); cl.append(BS-2); g=np.array(g); cl=np.array(cl); nf=len(g); log('C grid: %d distances, %d pairs'%(nf,nf*(nf+1)//2)); gm=np.r_[(g[1:]+g[:-1])/2,g[-1]]
K1=[np.array([[2*q[3],2*q[3]+q[4]],[2*q[3]+q[4],2*(q[3]+q[4]+q[5])]]) for q in q12]; Kq=[np.linalg.eigh(k) for k in K1]; Ka=[np.linalg.eigh(abs(k)) for k in K1]
SUB=1
def feats(I,u0,u1,na,ns,frac):
    """signed Fourier features of the strings of the distances g[I] (consecutive) for one direction bin: main part and losses"""
    J=np.arange(max(I[0]-1,0),min(I[-1]+2,nf)); n=len(J); gn=np.r_[g[J][1:],g[J][-1]]; R=np.ascontiguousarray(np.r_[g[J],g[J]+(gn-g[J])/(2*SUB),g[J]+(gn-g[J])/SUB]); nb=12*ns; buf=np.zeros((3*n,nb+1,na),f32); D_.digits(3*n,P(R),ctypes.c_double(u0),ctypes.c_double(u1),na,nb,ctypes.c_double(1/36/ns),4,P(buf)); hx=1/np.cos((u0+u1)/2)**2
    B=torch.from_numpy(buf); N=B[:,1:]; X=torch.stack([(B[:,:1]-N).clamp(min=0),N],1); a=X[:n]; e=(X[n:2*n-1]-(a[:-1]+X[2*n:3*n-1])/2).contiguous().numpy(); dl=np.zeros_like(e); rs=np.zeros_like(e); RS.reset2(ctypes.c_long(e.size//na),na,P(e),P(dl),P(rs))
    def up(A): A=torch.from_numpy(A); z=torch.zeros_like(A[:1]); return torch.maximum(torch.cat([z,A]),torch.cat([A,z]))
    k=I-J[0]; dl=up(dl)[k]; rs=up(rs)[k]; a=a[k]; w=(a*(1-a)).clamp(min=0).sqrt(); m=((a>1e-6)&(a<1-1e-6)).float(); w3=m*a.clamp(1e-9,1)**.75*(1-a).clamp(1e-9,1)**.25; gr=torch.maximum((a.roll(-1,3)-a).abs(),(a.roll(1,3)-a).abs()); F=[]; S=[]
    for l in range(nb):
        W=np.pi*np.clip((hx-1-l/36/ns)*36*ns,0,1)/36/ns*1e4*frac
        if W<=0: continue
        for (ev,V),main in ((Kq[l//ns],1),(Ka[l//ns],0)):
            for q in range(2):
                if abs(ev[q])<1e-7: continue
                c=np.sqrt(W*abs(ev[q])); mix=lambda A:float(c*V[0,q])*A[:,0,l]+float(c*V[1,q])*A[:,1,l]; s=np.sign(ev[q])
                if main: F.append(mix(a)); S.append(-s)
                else:
                    pass
                    for p,r in ((gr,dl),(a,rs)): x,y=mix(p)/2,mix(r)*2; F+=[(x+y)/2**.5,(x-y)/2**.5]; S+=[s,-s]
    for l in range(nb):
        W=np.pi*np.clip((hx-1-l/36/ns)*36*ns,0,1)/36/ns*1e4*frac; k=K1[l//ns]
        if W<=0: continue
        F.append(float(np.sqrt(W*abs(k[1,1])))*w[:,1,l]); S.append(1.)
        if k[0,0]>1e-7:
            ev,V=np.linalg.eigh(np.array([[k[0,0],k[0,1]],[k[0,1],0.]]))
            for q in range(2): F.append(float(np.sqrt(W*abs(ev[q])))*(float(V[0,q])*w3[:,0,l]+float(V[1,q])*w3[:,1,l])); S.append(np.sign(ev[q]))
    f=torch.fft.rfft(torch.stack(F,1),dim=2)/na; return torch.cat([f.real,f.imag],1).permute(2,0,1).contiguous(),torch.tensor(np.r_[S,S],dtype=torch.float32)
CS={}
def theta(C,na):
    """modes -> values on the NG+1 grid angles (largest value within half a grid step)"""
    NK=na//2+1
    if na not in CS: CS[na]=torch.cos(torch.arange(NK)*2*np.pi/na*torch.arange(NK)[:,None]).float()
    v=torch.einsum('kij,kt->ijt',C,CS[na]); p=na//2//NG
    if p==1: return v
    v=torch.cat([v[...,:1].expand(*v.shape[:2],p//2),v,v[...,-1:].expand(*v.shape[:2],p//2)],2); return torch.nn.functional.max_pool1d(v,p+1,p)
def fac(NK): a=torch.full((NK,),2.); a[0]=1; a[-1]=1; return a[:,None,None]
b_=[0,.3,1.6,2.6,3.7,4.6,5.8,6.9,7.6,9,14,24,35,46,99]; FA=9; gs=[np.where((g>=x)&(g<y))[0] for x,y in zip(b_[:-1],b_[1:])]; 
U=torch.from_file('U3.raw',shared=True,size=nf*nf*(NG+1),dtype=torch.float32).view(nf,nf,NG+1)
def run(pairs,nu,na,ns):
    NK=na//2+1; use=sorted({x for p in pairs for x in p}); acc={p:torch.zeros(NK,len(gs[p[0]]),len(gs[p[1]])) for p in pairs}
    for b in range(nu):
        F={x:feats(gs[x],np.pi/6*b/nu,np.pi/6*(b+1)/nu,na,ns,1/nu) for x in use}
        for (x,y),A in acc.items(): torch.baddbmm(A,F[x][0]*F[x][1],F[y][0].transpose(1,2),out=A)
    for (x,y),A in acc.items(): v=theta(A*fac(NK),na); U[gs[x][0]:gs[x][-1]+1,gs[y][0]:gs[y][-1]+1]=v; U[gs[y][0]:gs[y][-1]+1,gs[x][0]:gs[x][-1]+1]=v.transpose(0,1)
    log('done',pairs[:3],'... bins',nu,'cells',na,'bands',ns)

# finer tiles, minimum with the table U3.raw in place: PART 0 = smallest distances, PART k/K = near-diagonal windows beyond 9 (all angles)
part,K=int(os.environ['PART']),int(os.environ.get('PARTS','1'))
def block(I,nu,na,ns):
    A=torch.zeros(na//2+1,len(I),len(I))
    for b in range(nu): Fq,Sg=feats(I,np.pi/6*b/nu,np.pi/6*(b+1)/nu,na,ns,1/nu); torch.baddbmm(A,Fq*Sg,Fq.transpose(1,2),out=A)
    return theta(A*fac(na//2+1),na)
if part==0:
    I=np.where(g<.12)[0]; v=block(I,96,1024,8); W=U[:len(I),:len(I)]; log('small: mean change',float((v-W).mean()),'at the smallest pair',float(W[0,0,100]),float(v[0,0,100])); torch.minimum(W,v,out=W)
else:
    SUB=2; ws=[]; x=8.9
    while x<56: ws.append(np.where((g>=x)&(g<x+.82))[0]); x+=.41
    ws=[w for w in ws if len(w)>2][part-1::K]; log('windows',len(ws))
    for k,I in enumerate(ws):
        v=block(I,32,4096,1); W=U[I[0]:I[-1]+1,I[0]:I[-1]+1]
        if k%10==0: j=len(I)//2; log('window %d at %.2f: spike at 60 deg %.2f -> %.2f, at 0 %.2f -> %.2f'%(k,g[I[j]],W[j,j,171],v[j,j,171],W[j,j,0],v[j,j,0]))
        torch.minimum(W,v,out=W)
log('finished')
