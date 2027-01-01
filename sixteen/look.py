from base import *
from tree import inv,s as SV,W as WW,S as SS
np.set_printoptions(precision=4,suppress=True,linewidth=170)
T=np.load('out/Lc16.npz')['tab']; n=16
def indep(X):
    v=0
    for k in range(n):
        R=np.array([inv(*(X[j]-X[k])) for j in range(n) if j!=k]); M=(R<=1).sum(0)
        for l in range(12): v+=WW[l]@T[l][M*32+(R<=SV[l]**-.5).sum(0)]
    return const(n)+v
for f in ('1','2'):
    d=np.load('out/stress%s.npz'%f)
    for k in ('clumps','sym6','15+1','lattice'):
        X=d[k]; r=[]
        for S in (8192,32768,65536,262144): setup(S); r.append(float(const(n)+(hist(X[None])*T).sum()))
        D=np.linalg.norm(X[:,None]-X,axis=-1); print(k,'h.cpp',np.round(r),'indep %.0f'%indep(X),'diam %.3f dmin %.5f'%(D.max(),dm(X[None])[0]),'groups(<.05):',sorted([int((D[i]<.05).sum()) for i in range(n)],reverse=True)[:16])
X=np.load('out/stress2.npz')['clumps']; print(X); setup(65536); h=hist(X[None])[0]; g=(h*T).sum(0).reshape(32,32)[:16,:16]; i=np.dstack(np.unravel_index(np.argsort(g.ravel())[:6],(16,16)))[0]; print([(int(a),int(b),round(float(g[a,b]))) for a,b in i])
print('T(0,0) by ring',T[:,0].round(2)); print('T(15,0..3) ring 0',T[0,15*32:15*32+4].round(2))
