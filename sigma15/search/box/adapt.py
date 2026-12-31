"""adapt.py CERT.pt SEED NP : cost of part C with refinement only where needed. For random pairs (r, s) per region: budget(theta) = (-MARGIN - Phi without losses)/3, the coarsest level whose loss fits at all angles.
level j: distance step 2^-j * 4 h0, cells 512*2^j (<= 16384), bins 8..64. Prints one line per pair to OUT; summary by adaptsum.py"""
import sys,os,time; sys.path[:0]=['box','.']; import numpy as np,torch; from fastv import gram; cert,seed,NP=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]); th=int(os.environ.get('TH','3')); MG=float(os.environ.get('MARGIN','.3')); t0=time.time(); SECS=float(os.environ.get('SECS','70')); SM=int(os.environ.get('SMALL','0'))
s=open('box/win.py').read(); A=s.index('import sys,os,time'); B=s.index('g=[];cl=[]'); sys.argv=['x','x']; G={}; exec(s[A:B],G); exec(s[s.index('K1=[np.array'):s.index('SUB=1')]+open('box/feats5.py' if os.environ.get('SUP') else 'box/feats4.py').read(),G); G['SUB']=1
q={}; sys.argv=['x','wZ.pt',cert,'0','x']; os.environ['NODES']='latt'; exec(open('box/train2.py').read().split("if __name__=='__main__'")[0],q); torch.set_num_threads(th); rng=np.random.default_rng(seed)
E=[.002,.05,.3,1.5,4,9,14,28,55.9]; reg=[(0,0),(1,0),(1,1)] if SM else [(i,j) for i in range(2,8) for j in range(i+1)]; h0=lambda r:max(2e-4,.0216*r) if r<.3 else min(.0054*r,.016); LV=[(4*2.**-j,min(16384,512*2**j),min(64,int(8*2**(j/2)))) for j in range(8)]
if SM: LV=[(2,512,16,4),(1,512,32,8),(1,512,64,16),(.5,512,128,16),(.5,1024,192,32),(.25,1024,256,48)]
KK=np.array(sorted({abs((i*i+i*j+j*j)**.5*2+e) for i in range(30) for j in range(30) for e in (-2,0,2)}))
def sten(x,h):          # cells never straddle a kink |lattice length + {-2,0,2}| below 10.2
    k=KK[(KK<10.2)&(KK>.01)]; a=k[(k<=x)&(k>x-h)]; b=k[(k>x)&(k<x+h)]; lo=a.max()+1e-7 if len(a) else x-h; hi=b.min()-1e-7 if len(b) else x+h; m=min(max(x,lo+1e-8),hi-1e-8); return [lo,m,hi]
L=q['L'].detach()*q['mask'][:,:,None]; M=L@L.transpose(1,2); done=0
jobs=[(p,i,j) for p in range(NP) for (i,j) in reg]; PR=None
if os.environ.get('HARDP'):          # pairs from the hardest triangles of a run and from lattice distances
    H=np.sort(np.load(os.environ['HARDP'])['C'][:3000],1); LT=[2,3.4641016151,4,5.2915026221,6,6.9282032303,7.2111025509,8,10,12,14,16,20,24,28,3.4641016151*4,3.4641016151*6]; PR=[]
    for x in H[rng.permutation(len(H))[:200]]: a=rng.permutation(3); PR.append((x[a[0]],x[a[1]]))
    LP=[(LT[a]+e,LT[b]+f) for a in range(len(LT)) for b in range(a+1) for e,f in ((0,0),(1e-3,-1e-3))]; LP=[LP[z] for z in rng.permutation(len(LP))]; PR=[x for z in zip(PR,LP) for x in z]; PR=[(2+a,2+b) for a in (-1e-3,-1e-4,-1e-5,1e-5,1e-4,1e-3) for b in (-1e-3,-1e-4,-1e-5,1e-5,1e-4,1e-3) if a>=b]*(os.environ.get('TWO','0')=='1')+PR; jobs=[(p,0,0) for p in range(len(PR))]
for p,i,j in jobs:
    if time.time()-t0>SECS: break
    r=rng.uniform(E[i],E[i+1]); s_=rng.uniform(E[j],E[j+1]); r,s_=PR[p] if PR else (np.exp(rng.uniform(np.log(E[i]),np.log(E[i+1]))),np.exp(rng.uniform(np.log(E[j]),np.log(E[j+1])))) if SM else (r,s_); th_=np.arange(1,1025)*np.pi/1024; c=np.sqrt(r*r+s_*s_-2*r*s_*np.cos(th_)); ok=(c>=.001)&(c<=56)&(c>abs(r-s_)); C=torch.tensor(np.stack([np.full(1024,r),np.full(1024,s_),c],1)[ok])
    if not len(C): continue
    with torch.no_grad(): phi0=(q['ker'](C,M)+q['lin'](C)).numpy()
    bud=(-MG-phi0)/3; R=[s_,r]; X=gram(np.array(R),1024,64,2048,4,3)[:,0,1].numpy(); k=np.arange(1024); ex=(np.cos(np.outer(th_[ok],k))@X); lev=99; worst=[]
    def ev(f,na,nu,ns=0):
        cs=[np.clip(sten(x,f*h0(x)),1e-5,99) for x in R]
        if SUPR: cs=[(max(c[0],c[1]-f*h0(x)/2),c[1],min(c[2],c[1]+f*h0(x)/2)) for c,x in zip(cs,R)]
        G['g']=np.concatenate(cs); G['nf']=6; ns=ns or (8 if max(r,s_)<.3 else 1); P=torch.zeros(na//2+1); a1,a2=(cs[0],cs[1]) if SUPR else (np.array([1]),np.array([4]))
        for b in range(nu): u=(np.pi/6*b/nu,np.pi/6*(b+1)/nu,na,ns,1/nu); x,S=G['feats'](a1,*u); y,_=G['feats'](a2,*u); P+=(x[:,0]*S*y[:,0]).sum(1)
        P[1:-1]*=2; P=P.numpy(); K=min(len(P),4097); return float((np.cos(np.outer(th_[ok],np.arange(K)))@P[:K]-ex-bud).max())
    SUPR=bool(os.environ.get('SUP')); best=None
    for l,p_ in enumerate(LV):
        w=ev(*p_); worst.append(w)
        if w<=0: lev=l; best=p_; break
    if best and os.environ.get('COMBO'):           # coarsen one parameter at a time while it still fits
        for d in (0,1,2):
            while True:
                t=list(best); t[d]=t[d]*2 if d==0 else t[d]//2
                if t[0]>16 or t[1]<256 or t[2]<2 or ev(*t)>0: break
                best=tuple(t)
    m=int(np.argmin(bud)); print(i,j,'%.4f %.4f'%(r,s_),lev,*(('%g,%d,%d'%tuple(best[:3])+('x%d'%best[3] if len(best)>3 else '') if best else 'none',) if os.environ.get('COMBO') else ()),'%.3f %.3f'%(bud.min(),c[ok][m]),' '.join('%.2f'%w for w in worst),flush=True); done+=1
