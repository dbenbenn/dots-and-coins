"""adapt.py DIR TAG [BELOW] : hard triangles of the training run TAG (TAG.hard.npz, TAG.pt) and local maxima from random starts, with Phi > max + BELOW (default -1) against DIR/T.pt: at the T-cell pairs of their corners raise the level by one and the number of parts (1, 4, 8), recompute (only corners whose raise is at least .6 of the largest of the triangle, or 1.2).
Prints Phi on the hard set before and after. A pair whose raise fell by less than GAIN (.1) at all hard corners the last time is not raised again (DIR/sat.npy). DRY=1: only counts."""
import sys,os,collections; ar=sys.argv[:]; import numpy as np,torch; sys.path[:0]=['box/tab']; D,TAG=ar[1],ar[2]; TG=float(ar[3]) if len(ar)>3 else -1.
def load():
    q={}; sys.argv=['x',D+'/T.pt',TAG+'.pt','0','x']; os.environ['NODES']='old'; os.environ.setdefault('TH','8'); exec(open('box/train2.py').read().split("if __name__=='__main__'")[0],q); return q
def phi(q,R):
    with torch.no_grad(): return torch.cat([q['ker'](x)+q['lin'](x) for x in R.split(4000)]).numpy()
if os.path.getmtime(D+'/lev.npy')>os.path.getmtime(D+'/T.pt'): import subprocess; print('T.pt is older than the levels (a run was cut off): remade'); subprocess.run([sys.executable,'box/tab/state.py','table',D],check=True)
q=load(); torch.set_num_threads(int(os.environ['TH'])); torch.manual_seed(1); R=[torch.tensor(np.load(TAG+'.hard.npz')['C'])]
with torch.no_grad():          # local maxima from many random starts
    Q=q['L']*q['mask'][:,:,None]; M=Q@Q.transpose(1,2)
    for _ in range(int(os.environ.get('STARTS','25'))): A=q['sample'](60000); a=q['ker'](A,M)+q['lin'](A); R.append(q['climb'](A[a.argsort(descending=True)[:8000]],10,M)[0])
R=torch.cat(R); v=phi(q,R); TG=float(os.environ['ABS']) if 'ABS' in os.environ else v.max()+TG; m=v>TG; print('hard set %d: max %.3f, above %g: %d'%(len(v),v.max(),TG,m.sum())); R=R[m]; C=R.numpy(); NS=q['NS']; K=len(NS)-1
def raises(q):          # raise at the three corners, with the T cells
    o=[]; f=lambda x:np.clip(np.searchsorted(NS,x,'right')-1,0,K-1)
    for a in range(3):
        x,y,z=C[:,(a+1)%3],C[:,(a+2)%3],C[:,a]; t=np.arccos(np.clip((x*x+y*y-z*z)/(2*x*y),-1,1)); k=np.minimum((t/np.pi*1024).astype(int),1023); i,j=f(x),f(y); p=lambda u,c:torch.tensor(((u-NS[c])/(NS[c+1]-NS[c])).clip(0,1)).float(); T=lambda u:torch.tensor(u); o.append(np.stack([np.maximum(i,j),np.minimum(i,j),q['rz'](T(i),T(j),p(x,i),p(y,j),T(k)).numpy()],1))
    return np.concatenate(o)
z0=raises(q); v0=v[m]; del q
from state import *; s=State(D); f=D+'/sat.npy'; sat=np.load(f) if os.path.exists(f) else np.zeros((K,K),bool); L,P=s.lev.copy(),s.sp.copy(); U=[]; full=0
TOP={'BB':4,'CB':5,'CC':5,'DC':4,'DD':4}          # the steps beyond cost too much in the kernel
big=np.tile(z0[:,2].reshape(3,-1).max(0),3); pick=z0[:,2]>=np.minimum(.6*big,1.2)          # corners with a small raise are left alone
for i,j in np.unique(z0[pick,:2].astype(int),axis=0):
    l=min(L[i,j]+1,max(L[i,j],min(TOP.get(s.cl[i,j],9),len(LAD[s.cl[i,j]])-1))); p={1:4,4:8,8:8}[int(P[i,j])] if NS[i+1]-NS[i]>.02 or NS[j+1]-NS[j]>.02 else P[i,j]
    if sat[i,j] or (l,p)==(L[i,j],P[i,j]): full+=1; continue
    U.append((i,j)); L[i,j]=L[j,i]=l; P[i,j]=P[j,i]=p
print('pairs at hard corners: %d to raise, %d saturated or at the top;'%(len(U),full),'new levels',dict(sorted(collections.Counter((s.cl[i,j],int(L[i,j]),int(P[i,j])) for i,j in U).items())),flush=True)
if 'DRY' in os.environ or not U: sys.exit()
s.apply(L,P); del s; q=load(); v1=phi(q,R); z1=raises(q); G=np.full((K,K),-1.); np.maximum.at(G,(z0[:,0].astype(int),z0[:,1].astype(int)),z0[:,2]-z1[:,2])
for i,j in U: sat[i,j]=sat[j,i]=G[i,j]<float(os.environ.get('GAIN','.1'))
np.save(f,sat); print('after: max Phi %.3f, above %g: %d; gain per triangle: median %.2f, 10%% %.2f, 90%% %.2f; newly saturated %d'%(v1.max(),TG,(v1>TG).sum(),*np.percentile(v0-v1,[50,10,90]),sum(sat[i,j] for i,j in U)),flush=True)
