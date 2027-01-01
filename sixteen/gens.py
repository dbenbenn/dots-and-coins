"""gens.py: start families for the adversary: symmetric sets, lattice pieces of any scale and with two orientations, clumps, a hard (n-1)-point set plus a point"""
import numpy as np
S3=3**.5; A0=np.array([(2*a+b,S3*b) for a in range(-6,7) for b in range(-6,7)])
def sym(m,n,rng):
    X=[]
    for _ in range(m):
        k=int(rng.choice([2,3,4,5,6])); P=[]
        while len(P)<n:
            r=np.exp(rng.uniform(np.log(.05),np.log(4))); a=rng.uniform(0,7)
            if n-len(P)<k: P.append((rng.normal(0,.2),rng.normal(0,.2))); continue
            P+=[(r*np.cos(a+2*np.pi*j/k),r*np.sin(a+2*np.pi*j/k)) for j in range(k)]
        X.append(np.array(P[:n])+rng.normal(0,1e-3,(n,2)))
    return np.array(X)
def latt(m,n,rng):
    o=[]
    for _ in range(m):
        f=np.exp(rng.uniform(np.log(.2),np.log(1.2))) if rng.random()<.6 else float(rng.choice([1,.5,1/S3,S3/2,2/S3])); B=A0[np.argsort(((A0-rng.uniform(-1,1,2))**2).sum(1))][:n]*f
        if rng.random()<.3: h=n//2; t=rng.uniform(0,1); R=np.array([[np.cos(t),-np.sin(t)],[np.sin(t),np.cos(t)]]); B=np.r_[B[:n-h],B[:h]@R+rng.uniform(-3,3,2)]
        o.append(B+rng.normal(0,.01,(n,2)))
    return np.array(o)
def clump(m,n,rng):
    o=[]
    for _ in range(m): g=rng.integers(1,6); C=rng.uniform(-2,2,(g,2)); o.append(C[rng.integers(0,g,n)]+rng.normal(0,1,(n,2))*np.exp(rng.uniform(np.log(.01),np.log(.8))))
    return np.array(o)
def plus(m,n,rng,H):
    Y=H[rng.integers(0,len(H),m)]; Y=np.stack([y[rng.permutation(n)[:n-1]] for y in Y]) if Y.shape[1]==n else Y
    return np.concatenate([Y,Y.mean(1,keepdims=True)+rng.uniform(-3,3,(m,1,2))],1)
def mix(m,n,rng,H=None):
    k=m//4; Z=[sym(k,n,rng),latt(m-3*k,n,rng),clump(k,n,rng),plus(k,n,rng,H) if H is not None else latt(k,n,rng)]; Z=np.concatenate(Z); return Z-Z.mean(1,keepdims=True)
