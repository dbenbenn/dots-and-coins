"""singular.py K fit.npz [nphi ndir]: H - P close to the singular places, direction by direction: x = lattice point + rho e, x = w + lattice point + rho e, rho = 1e-6 .. 1e-2, at all nodes and middles of the cells; H by brute force (hp) up to rho = 1e-3, by hcell beyond; also w = lattice point + rho e for z near 2"""
from polish import *
RH=[1e-6,1e-5,1e-4,1e-3,3e-3,7e-3,1e-2,2e-2]
def points(nd,npsi,nd_,rh):
    o=[]; al=(np.arange(nd_)+.37)*2*np.pi/nd_
    for k in range(len(nd)-1):
        for t in (0.,.5,1.) if k==len(nd)-2 else (0.,.5):
            z=nd[k]*(1-t)+nd[k+1]*t; ps=(np.arange(npsi)+.43)*np.pi/6/npsi
            if abs(z-2)<.02: ps=np.r_[1e-6,1e-5,1e-4,3e-4,1e-3,3e-3,ps]
            for sh in (0,1):
                P_,A=np.meshgrid(ps,al,indexing='ij'); o.append(np.stack([rh*np.cos(A)+sh*z*np.cos(P_),rh*np.sin(A)+sh*z*np.sin(P_),P_,0*A+k,0*A+t],-1).reshape(-1,5))
    return np.concatenate(o)
def scan(f,K,nd,a,npsi=60,nd_=72):
    r=[]
    for rh in RH:
        p=points(nd,npsi,nd_,rh); q=np.c_[p[:,:3],zof(nd,p)]; h=hp(q,5760)[:,1 if K=='E' else 0]+.01 if rh<=1e-3 else Hs(q,K=='E'); g=h-Pat(f,a,p); r.append((rh,p,g))   # Hs: brute force where w, x or x - w is within 1e-3 of the lattice (hcell is far too large there)
    return r
def seeds2(f,K,nd,a,near=.03,npsi=60,nd_=72):
    """points of the singular scan with H - P > .01 in the cells with a node within `near` of z = 2 (x or x - w next to the lattice while w is next to (2, 0)); the best direction for each (cell, t, psi, rho, side)"""
    c=[k for k in range(len(nd)-1) if min(abs(nd[k]-2),abs(nd[k+1]-2))<near]
    if not c: return np.zeros((0,5)),np.zeros(0)
    P_,G_=[],[]
    for rh,p,g in scan(f,K,nd,a,npsi,nd_):
        s=np.isin(p[:,3].astype(int),c); p,g=p[s],g[s]; g=g.reshape(-1,nd_); i=g.argmax(1); p=p.reshape(-1,nd_,5)[np.arange(len(g)),i]; g=g[np.arange(len(g)),i]; P_.append(p[g>.01]); G_.append(g[g>.01])
    return np.concatenate(P_),np.concatenate(G_)
if __name__=='__main__':
    K,fn=sys.argv[1:3]; A=[int(x) for x in sys.argv[3:]]; Z=np.load(fn); f=Fr(n=N,na=NA); nd=Z['z']; a=list(Z['a'])
    for rh,p,g in scan(f,K,nd,a,*A):
        c=[g[p[:,3]==k].max() for k in range(len(nd)-1)]; i=g.argmax(); print('rho %.0e: max H - P %.3f at'%(rh,g.max()),p[i].round(4),'share > 0.02: %.4f'%(g>.02).mean(),'| per cell',np.round(c,2),flush=True)
    print('room',Z['left'].round(3))
