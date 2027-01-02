"""hgrid.py K z0 z1: the values of H (K = J) or of one corner (K = E) on the shifted grids at all nodes and middles of the cells of data/allow.json within [z0, z1]; resumable; ~/.cache/rotlatM/K-z.npy [offset, psi, i, j]"""
from core import *; import json
CD=os.path.expanduser('~/.cache/rotlatM/'); OF=[(0,0),(.5,.5),(.5,0),(0,.5)]; N,NA=108,360
def cells(K,z0=0,z1=9): return [c for c in json.load(open(os.path.dirname(os.path.abspath(__file__))+'/../data/allow.json'))[K] if c[0]>=z0-1e-9 and c[1]<=z1+1e-9]
def runs(K,z0=0,z1=9):
    r=[]
    for c in cells(K,z0,z1):
        if r and abs(r[-1][-1][1]-c[0])<1e-9: r[-1].append(c)
        else: r.append([c])
    return r
def get(f,K,z,make=True):
    fn=CD+'%s-%.7f.npy'%(K,z)
    if os.path.exists(fn): return np.load(fn,mmap_mode='r')
    if not make: raise SystemExit('missing '+fn)
    h=np.stack([f.H(z,np.array(o)+[.013,.029],K=='E') for o in OF]); np.save(fn+'.tmp.npy',h); os.replace(fn+'.tmp.npy',fn); return h
DG=np.pi/180
# extra angles: near z = 2 (w next to a lattice point at psi = 0) and, for long w, between the slices of the grid; tag: (angles, shifted grids, z range)
XS={'x':([1e-4,4e-4,1.5e-3,4e-3],(0,1,2,3),1.96,2.04),'y':(np.arange(1,9)*DG,(0,1,2,3),1.4,2.1),'u':(np.arange(9,30)*DG,(2,3),1.4,2.1),'w':(list(np.arange(0,.0241,.004)),(0,1,2,3),1.985,2.03)}
# 'w': next to the W point (w = (2, 0)) H changes on scales far below the resolution in psi of the polynomials (and jumps at W itself): the value at the slice psi_s is
# the largest H over psi in [psi_s - 2e-3, psi_s + 2e-3] (log grid down to 1e-8, and psi = 0), brute force (hp) where |w - (2, 0)| < 1e-3 (hcell is good beyond); for J only at |z - 2| < 1e-4
def wps(z):
    """angles 0 and from 1e-8 to .026 with steps |w - (2, 0)|/40"""
    o=[] if abs(z-2)<1e-12 else [0.]; p=1e-8   # w = (2, 0) itself is excluded (hypotheses of PrB: w, x, x - w off the lattice)
    while p<.026: o.append(p); p+=max(np.hypot(z*np.cos(p)-2,z*np.sin(p))/40,1e-9)
    return np.array(o)
def tags(z,K='E'): return [t for t,v in XS.items() if v[2]<z<v[3] and (t!='w' or K=='E' or abs(z-2)<1e-4)]
def wenv(f,K,z,o):
    n=f.n; i,j=np.meshgrid(np.arange(n)+o[0],np.arange(n)+o[1],indexing='ij'); X=np.stack([2*i/n+j/n,S3*j/n],-1).reshape(-1,2); W=wps(z); h=np.zeros((len(W),len(X)),np.float32)
    for k,ps in enumerate(W):
        q=np.c_[X,np.full(len(X),ps),np.full(len(X),z)]; v=Hpt(q,K=='E')
        if np.hypot(z*np.cos(ps)-2,z*np.sin(ps))<1e-3: v=np.minimum(v,hp(q,2880)[:,1 if K=='E' else 0]+.05)
        h[k]=v
    o_=[h[(W>=s-2e-3-1e-12)&(W<=s+2e-3)].max(0) for s in XS['w'][0]]
    if abs(z-2)<1e-12:
        # at W itself only the limits count: w = (2, 0) + rho (cos th, sin th) from every direction of the (psi, z) plane (psi >= 0), into the slice psi = 0
        for rho in (1e-7,1e-6,1e-5):
            for th in np.linspace(0,np.pi,25):
                w=np.array([2+rho*np.cos(th),rho*np.sin(th)]); q=np.c_[X,np.full(len(X),np.arctan2(w[1],w[0])),np.full(len(X),np.hypot(*w))]; o_[0]=np.maximum(o_[0],np.minimum(Hpt(q,K=='E'),hp(q,2880)[:,1 if K=='E' else 0]+.05))
    return np.stack([v.reshape(n,n) for v in o_])
def getx(f,K,z,t):
    fn=CD+'%s%s-%.7f.npy'%(t,K,z); ps,of,_,_=XS[t]
    if os.path.exists(fn): return np.load(fn,mmap_mode='r')
    if t=='w': h=np.stack([wenv(f,K,z,np.array(OF[o])+[.013,.029]) for o in of]); np.save(fn+'.tmp.npy',h); os.replace(fn+'.tmp.npy',fn); return h
    h=np.stack([f.slices(ps).H(z,np.array(OF[o])+[.013,.029],K=='E') for o in of]); np.save(fn+'.tmp.npy',h); os.replace(fn+'.tmp.npy',fn); return h
def zz(r): n=[r[0][0]]+[c[1] for c in r]; return n,[(a+b)/2 for a,b in zip(n,n[1:])]
if __name__=='__main__':
    K=sys.argv[1]; f=Fr(n=N,na=NA); Z=[z for r in runs(K,float(sys.argv[2]),float(sys.argv[3])) for l in zz(r) for z in l]; t=time.time()
    for i,z in enumerate(Z): get(f,K,z); [getx(f,K,z,u) for u in tags(z,K)]; print('%d/%d %.0fs'%(i+1,len(Z),time.time()-t),flush=True)
