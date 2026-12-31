"""addnode.py OLD NEW R0 : state NEW = state OLD with one more T node R0 before the first one. The new T cell [R0, first node] and the old first cell (which used to cover the distances from 0 on) are computed anew with the levels and parts of the old first cell; all else is taken over."""
import sys; ar=sys.argv[:]; sys.path[:0]=['box/tab']; import shutil; from state import *; O,N,r0=ar[1],ar[2],float(ar[3]); os.makedirs(N,exist_ok=True)
if not os.path.exists(N+'/lev.npy'):
    ns=np.load(O+'/NS.npy'); assert r0<ns[0]; np.save(N+'/NS.npy',np.r_[r0,ns]); K=len(ns)-1; Z=torch.zeros(K+1,K+1,1024); Z[1:,1:]=torch.load(O+'/Z.pt'); torch.save(Z,N+'/Z.pt'); del Z
    for n,e in (('lev',np.int8),('sp',np.int8)):
        a=np.load(O+'/%s.npy'%n); b=np.zeros((K+1,K+1),a.dtype); b[1:,1:]=a; b[0,1:]=a[0]; b[1:,0]=a[:,0]; b[0,0]=a[0,0]; np.save(N+'/want_%s.npy'%n,b); c=b.copy(); c[:2,:]=-1 if n=='lev' else 1; c[:,:2]=-1 if n=='lev' else 1; np.save(N+'/%s.tmp.npy'%n,c)
    s=torch.load(O+'/sub.pt'); torch.save({(i+1,j+1):v for (i,j),v in s.items() if min(i,j)>0},N+'/sub.pt'); del s; os.replace(N+'/sp.tmp.npy',N+'/sp.npy'); os.replace(N+'/lev.tmp.npy',N+'/lev.npy'); print('copied',flush=True)
s=State(N); print('nodes',s.NS[:4],'to compute',int((np.tril(s.lev)<0).sum()),flush=True); s.apply(np.load(N+'/want_lev.npy'),np.load(N+'/want_sp.npy'))
for i in range(3): print('raise mean',[round(float(s.Z[i,j].mean()),2) for j in range(4)],'first part',[round(float(s.sub[max(i,j),min(i,j)][0,0].mean()),2) for j in range(3)])
