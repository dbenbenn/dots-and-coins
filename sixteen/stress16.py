"""stress16.py TABLE.npz SEED: fresh adversarial search against a frozen table: symmetric sets, lattice pieces of any scale, blobs, two and three clumps, hard 15-point sets plus one point."""
from base import *
from scipy.optimize import linprog
d=np.load(sys.argv[1]); T=d['tab']; n=16; rng=np.random.default_rng(int(sys.argv[2])); c=cells(n); print('largest excess of the table over [N>=1]: %.1e'%max((T[l][c[:,0]*32+c[:,1]]-(c[:,1]>0)).max() for l in range(NL)))
end=time.time()+float(sys.argv[3]); H15=np.concatenate([np.load('../fifteen/run_%s15.npz'%t)['X'] for t in 'tu']); best={}
def sym(m,k,mir):
    X=[]
    for _ in range(m):
        P=[]; 
        while len(P)<n:
            left=n-len(P); r=np.exp(rng.uniform(np.log(.05),np.log(4))); a=rng.uniform(0,7)
            if left<k: P.append((0,0)); continue
            P+=[(r*np.cos(a+2*np.pi*j/k),r*np.sin(a+2*np.pi*j/k)) for j in range(k)]
        X.append(np.array(P[:n])+rng.normal(0,1e-3,(n,2)))
    return np.array(X)
def latt(m): 
    A=np.array([(2*a+b,S3*b) for a in range(-5,6) for b in range(-5,6)]); o=[]
    for _ in range(m): B=A[np.argsort(((A-rng.uniform(-1,1,2))**2).sum(1))][:n]*np.exp(rng.uniform(np.log(.2),np.log(1.2))); o.append(B+rng.normal(0,.01,(n,2)))
    return np.array(o)
def clump(m):
    o=[]
    for _ in range(m): g=rng.integers(1,5); C=rng.uniform(-2,2,(g,2)); o.append(C[rng.integers(0,g,n)]+rng.normal(0,1,(n,2))*np.exp(rng.uniform(np.log(.01),np.log(.8))))
    return np.array(o)
def plus(m): Y=H15[rng.integers(0,len(H15),m)]; return np.concatenate([Y,Y.mean(1,keepdims=True)+rng.uniform(-3,3,(m,1,2))],1)
G={'sym2':lambda m:sym(m,2,0),'sym3':lambda m:sym(m,3,0),'sym5':lambda m:sym(m,5,0),'sym6':lambda m:sym(m,6,0),'lattice':latt,'clumps':clump,'15+1':plus}
while time.time()<end:
    for k,f in G.items():
        X=f(16); X=X-X.mean(1,keepdims=True); X=X[dm(X)>2e-4]; setup(1024,rng.uniform(0,1,2)); X,_=anneal(X,T,0,1500,float(rng.choice([.003,.01,.03])),1e-4,8.,int(rng.integers(1e6)),2e-4); X=X[dm(X)>1.9e-4]; setup(65536); v=const(n)+(hist(X)*T).sum((1,2)); i=v.argmin()
        if k not in best or v[i]<best[k][0]: best[k]=(v[i],X[i])
print({k:round(float(v[0])) for k,v in best.items()}); np.savez('out/stress%s.npz'%sys.argv[2],**{k:v[1] for k,v in best.items()})
