"""adapt2.py DIR TAG LAMBDA : like adapt.py, but by weight: softmax weights w (temperature TSOFT, default .1) of the hard triangles of the certificate TAG and of local maxima (STARTS) stand for the multipliers of the best certificate;
a pair of T cells holds the largest Phi up by W = sum of w * raise at its corners. Pairs with W > 1e-5 are split into parts (free in the kernel); the level goes up by one if .4 W > LAMBDA * (hours in the kernel that this costs, products and strings not yet used by other pairs).
LAMBDA: Phi per hour, e.g. .003. DRY=1: only counts. SATURATED pairs (DIR/sat2.npy: raise fell by less than 5 % the last time) stay."""
import sys,os,collections; ar=sys.argv[:]; import numpy as np,torch; sys.path[:0]=['box/tab']; D,TAG,LA=ar[1],ar[2],float(ar[3]); TE=float(os.environ.get('TSOFT','.1')); os.environ['NODES']='old'; os.environ.setdefault('SLOSS','.5')
def load():
    q={}; sys.argv=['x',D+'/T.pt',TAG+'.pt','0','x']; exec(open('box/train2.py').read().split("if __name__=='__main__'")[0],q); return q
def phi(q,R):
    with torch.no_grad(): return torch.cat([q['ker'](x,M)+q['lin'](x) for x in R.split(4000)]).numpy()
q=load(); torch.set_num_threads(int(os.environ.get('TH','8'))); torch.manual_seed(1); b_=D+'/bb_'+os.path.basename(TAG)+'.hard.npz'; R=[torch.tensor(np.load(f)['C']).clamp(1e-6,56) for f in [TAG+'.hard.npz']+[b_]*os.path.exists(b_)]          # with the unresolved boxes of the branch and bound (bb.sh)
with torch.no_grad():
    Q=q['L']*q['mask'][:,:,None]; M=Q@Q.transpose(1,2)
    for _ in range(int(os.environ.get('STARTS','25'))): A=q['sample'](60000); a=q['ker'](A,M)+q['lin'](A); R.append(q['climb'](A[a.argsort(descending=True)[:4000]],10,M)[0])
R=torch.cat(R); v=phi(q,R); m=v>v.max()-10*TE; R=R[m]; C=R.numpy(); v0=v[m]; vc=np.sort(v0)[-min(len(v0)//2,int(os.environ.get("NREF","20000")))]; w=np.exp((np.minimum(v0,vc)-vc)/TE); w/=w.sum();   # a few strays must not carry all the weight
print('triangles %d: max %.3f, weighted mean %.3f, effective number %.0f'%(len(v),v0.max(),(w*v0).sum(),1/(w*w).sum())); NS=q['NS']; K=len(NS)-1
def raises(q):
    o=[]; f=lambda x:np.clip(np.searchsorted(NS,x,'right')-1,0,K-1)
    for a in range(3):
        x,y,z=C[:,(a+1)%3],C[:,(a+2)%3],C[:,a]; t=np.arccos(np.clip((x*x+y*y-z*z)/(2*x*y),-1,1)); k=np.minimum((t/np.pi*1024).astype(int),1023); i,j=f(x),f(y); p=lambda u,c:torch.tensor(((u-NS[c])/(NS[c+1]-NS[c])).clip(0,1)).float(); T=torch.tensor; o.append((np.maximum(i,j),np.minimum(i,j),q['rz'](T(i),T(j),p(x,i),p(y,j),T(k)).numpy()))
    return [np.concatenate(u) for u in zip(*o)]
def heavy(I,J,z): W=np.zeros((K,K)); np.add.at(W,(I,J),np.tile(w,3)*z); return W
W=heavy(*raises(q)); del q
from state import *; from kcost import nst,arcs; s=State(D); f=D+'/sat2.npy'; sat=np.load(f) if os.path.exists(f) else np.zeros((K,K),bool); L,P=s.lev.copy(),s.sp.copy(); cn={}; SW=float(os.environ.get('SW','.1')); PW=float(os.environ.get('PW','.04'))          # cost of strings and products in compiled Lean against the kernel (lean/native/pairs/README.md, 28 December: 2732 h -> 280 h, 1762 h -> 66 h)
def cnt(f): return cn.setdefault(f,s.g.count(f))
def info(i,j,l):          # hours of the products, kinds of strings {(kind, T cell): hours}
    st=setting(s.NS[i],s.NS[j],l); f,na,nu,ns,DM,_,mo=st[:7]; D2,h=(st[7],st[9]) if len(st)>9 else (DM,f); far=int(mo=='F'); n,k=cnt(f)[i],cnt(h)[j]; return PW*n*k*(.5 if i==j and f==h else 1)*nst(nu,ns,mo)*12e-4*(na/512)**1.15/3600,{(g,nu,ns,far,d_,c):SW*cnt(g)[c]*(2+.003*arcs(max(s.NS[c],.003),g,na,nu,ns,far,d_))/3600 for g,d_,c in ((f,DM,i),(h,D2,j))}
use=collections.Counter()
for i in range(K):
    for j in range(i+1):
        for k in info(i,j,max(0,L[i,j]))[1]: use[k]+=1
hp=hs=0; U=[]; NL=collections.Counter(); I,J=np.where(W>1e-5)
for n in np.argsort(-W[I,J]):
    i,j=int(I[n]),int(J[n]); l=L[i,j]; fine=NS[i+1]-NS[i]>.02 or NS[j+1]-NS[j]>.02; c=False
    if fine and P[i,j]<8: P[i,j]=P[j,i]={1:4,4:8}[int(P[i,j])]; c=True
    for w_ in (W[i,j],.5*W[i,j]):          # one level, or two if the second is still worth it
        l=L[i,j]
        if l+1>=len(LAD[s.cl[i,j]]) or sat[i,j]: break
        a,b=info(i,j,l),info(i,j,l+1); dp=b[0]-a[0]; ds=sum(t for k,t in b[1].items() if not use[k])
        if .4*w_<=LA*(dp+ds): break
        L[i,j]=L[j,i]=l+1; hp+=dp; hs+=ds; c=True; NL[s.cl[i,j],int(l+1)]+=1
        for k in b[1]: use[k]+=1
    if c: U.append((i,j))
print('pairs with weight %d: %d changed, levels raised %s; + %.0f h products, + %.0f h strings'%(len(I),len(U),{'%s%d'%k:n for k,n in sorted(NL.items())},hp,hs),flush=True)
if 'DRY' in os.environ or not U: sys.exit()
L0=s.lev.copy(); s.apply(L,P); del s; q=load(); v1=phi(q,R); W1=heavy(*raises(q)); sat|=(L>L0)&((W1>.95*W)|(W1>.95*W).T)&((W+W.T)>0); np.save(f,sat)
print('after: weighted mean %.3f -> %.3f; max %.3f -> %.3f'%((w*v0).sum(),(w*v1).sum(),v0.max(),v1.max()),flush=True)
