"""state.py init DIR | apply DIR LEVELS.npy PARTS.npy | table DIR (T.pt from the saved state) : T on the whole C grid with a level per pair of T cells. DIR: TT.pt (nodes), Z.pt [K, K, 1024] (raise), lev.npy [K, K] (level, index into grid.LAD), T.pt (for train2.py / export3.py).
apply computes the raise of all pairs whose level differs from lev.npy (restartable: lev.npy is saved after each setting)."""
import sys,shutil; sys.path[:0]=['box/tab']; from grid import *
LTT=np.array(sorted({(i*i+i*j+j*j)**.5*2 for i in range(1,29) for j in range(29)})); LTT=LTT[LTT<57]
class State:
    def __init__(s,D):
        s.D=D; os.makedirs(D,exist_ok=True); s.NS=np.load(D+'/NS.npy') if os.path.exists(D+'/NS.npy') else torch.load('T71.pt',weights_only=False,mmap=True)['NS']; np.save(D+'/NS.npy',s.NS); s.g=Grid(s.NS); K=s.K=s.g.K
        if not os.path.exists(D+'/TT.pt'): torch.save(s.g.nodal(),D+'/TT.pt'); print('nodal done',flush=True)
        s.g.TT=torch.load(D+'/TT.pt'); s.Z=torch.load(D+'/Z.pt') if os.path.exists(D+'/Z.pt') else torch.zeros(K,K,1024); s.lev=np.load(D+'/lev.npy') if os.path.exists(D+'/lev.npy') else np.full((K,K),-1,np.int8)
        s.sp=np.load(D+'/sp.npy') if os.path.exists(D+'/sp.npy') else np.ones((K,K),np.int8); s.sub=torch.load(D+'/sub.pt') if os.path.exists(D+'/sub.pt') else {}
        s.cl=np.array([[cls(max(a,b),min(a,b)) for b in s.NS[:-1]] for a in s.NS[:-1]])
    def init(s):
        a=s.NS[:-1]; b=s.NS[1:]; R,S=np.maximum.outer(a,a),np.minimum.outer(a,a); L=np.zeros((s.K,s.K),np.int8); c=s.cl; near=R<9.5; L[R<16]=1; L[near&((c=='CC')|(c=='CB'))]=2; L[(c=='A0')|(c=='AA')|(c=='BA')]=0; L[c=='BB']=1; L[(c=='CA')&~near]=0
        d=(np.abs(np.subtract.outer(a,a))<=.35)&(S>=.3)&(R<9.5); L[d&(c!='BB')]=3; L[d&(c=='BB')]=2; la=np.array([(np.abs(LTT-(x+y)/2)<.008+(y-x)/2).any() for x,y in zip(a,b)]); u=np.logical_and.outer(la,la); L[u&(c!='BB')&(S>=.3)&(R<9.5)]=3; return L
    def init_split(s):          # parts per T cell: 8 where the two distances nearly agree, 4 for pairs of lattice lengths
        a=s.NS[:-1]; b=s.NS[1:]; S=np.minimum.outer(a,a); P=np.ones((s.K,s.K),np.int8); la=np.array([(np.abs(LTT-(x+y)/2)<.008+(y-x)/2).any() for x,y in zip(a,b)]); P[np.logical_and.outer(la,la)&(S>=.3)]=4; P[(np.abs(np.subtract.outer(a,a))<=.55)&(S>=1.9)]=8; return P
    def apply(s,L,P=None,CH=6000):
        P=s.sp if P is None else P; todo={}
        for i in range(s.K):
            for j in range(i+1):
                if L[i,j]!=s.lev[i,j] or P[i,j]!=s.sp[i,j]: todo.setdefault((setting(s.NS[i],s.NS[j],L[i,j]),int(P[i,j])),[]).append((i,j,L[i,j]))
        print('settings (parts):',' '.join('%s(%d):%d'%(k[0],k[1],len(v)) for k,v in todo.items()),flush=True); t0=time.time()
        def out(i,j,v):
            v=torch.where(v<-1e8,v*0,v); z=v.amax((0,1)); s.Z[i,j]=z; s.Z[j,i]=z; s.sub.pop((i,j),0)
            if len(v)>1: s.sub[int(i),int(j)]=v
        for (st,m),v in sorted(todo.items(),key=lambda z:(-z[0][0][0],z[0][1])):
            for a in range(0,len(v),CH):
                w=v[a:a+CH]; s.g.raises(st,[(i,j) for i,j,_ in w],out,m=m)
                for i,j,l in w: s.lev[i,j]=s.lev[j,i]=l; s.sp[i,j]=s.sp[j,i]=m
                if time.time()-t0>240: s.save(); t0=time.time()
        s.save(); s.table()
    def save(s):
        for n,z in (('Z.pt',s.Z),('sub.pt',s.sub)): torch.save(z,s.D+'/tmp'); os.replace(s.D+'/tmp',s.D+'/'+n)
        np.save(s.D+'/lev.npy',s.lev); np.save(s.D+'/sp.npy',s.sp)
    def table(s):
        K=s.K; Z=torch.zeros(K+1,K+1,1024); Z[:K,:K]=s.Z; SX=torch.full((K+1,K+1),-1,dtype=torch.int32); SM=torch.ones(K+1,K+1,dtype=torch.int32); n=0          # split cells: rows SX + a m + b of SZ, a = part of the larger index
        for (i,j),v in s.sub.items(): SX[i,j]=SX[j,i]=n; SM[i,j]=SM[j,i]=len(v); n+=len(v)**2
        SZ=torch.zeros(max(n,1),1024); n=0
        for (i,j),v in s.sub.items():
            if i==j: p=torch.arange(len(v)); v=v[torch.maximum(p[:,None],p[None]),torch.minimum(p[:,None],p[None])]          # one value for both orders: larger part first (what Lean checks)
            SZ[n:n+len(v)**2]=v.reshape(-1,1024); n+=len(v)**2
        torch.save({'SX':SX,'SM':SM,'SZ':SZ,'TT':s.g.TT,'Z':Z,'NS':s.NS,'q':np.load('q15.npz')['q'],'ZE':np.arange(1025)},s.D+'/T.tmp'); os.replace(s.D+'/T.tmp',s.D+'/T.pt'); shutil.copy('T72.pt.side.npz',s.D+'/T.pt.side.npz')
        E_=[0,.05,.3,1,1.9,2.1,4,9,14,60]; m=s.NS[:-1]; g=[np.where((m>=x)&(m<y))[0] for x,y in zip(E_[:-1],E_[1:])]; print('raise by region of the two distances: mean (mean of the largest over the angle)')
        for i,a in enumerate(g): print('%-5g'%E_[i],' '.join('%.2f(%.1f)'%(s.Z[a][:,b].mean(),s.Z[a][:,b].amax(-1).mean()) for b in g[:i+1]),flush=True)
if __name__=='__main__':
    s=State(sys.argv[2])
    if sys.argv[1]=='table': s.table(); sys.exit()
    s.apply(*((s.init(),s.init_split()) if sys.argv[1]=='init' else map(np.load,sys.argv[3:5])))
