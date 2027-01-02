"""repair.py K in.npz z0 z1 out.npz rounds sweeps n keep [fix] [pts.npz ...]: the smallest change (L2) of a finished fit at the nodes in [z0, z1] that satisfies the grids and all violating points found
(the search of polish plus the dense search of verify.py in every round); no tilting. fix = 1, L, R: both, the left, the right end node is not changed (it belongs to a neighboring cell too)"""
from polish import *
if __name__=='__main__':
    K,fn,z0,z1,out,rd,sw,n,keep=sys.argv[1],sys.argv[2],float(sys.argv[3]),float(sys.argv[4]),sys.argv[5],*map(int,sys.argv[6:10]); fix=sys.argv[10] if len(sys.argv)>10 else '0'; Z=np.load(fn); f=Fr(n=N,na=NA); run=runs(K,z0,z1)[0]
    for zd in os.environ.get('MERGE','').split():   # merged cells: the node zd is dropped, the two cells become one with the smaller allowance
        i=[k for k,c in enumerate(run) if abs(c[1]-float(zd))<1e-6][0]; run=run[:i]+[[run[i][0],run[i+1][1],min(run[i][2],run[i+1][2])]]+run[i+2:]
    nd=zz(run)[0]; ix=[int(abs(Z['z']-z).argmin()) for z in nd]; assert abs(Z['z'][ix]-nd).max()<1e-9
    S=Sup(f,K); mk=[f.mask(int(Z['Q'][i]),int(Z['M'][i])) for i in ix]; a0=[Z['a'][i].copy() for i in ix]
    if os.environ.get('FULL'): mk=[f.mask(24,60) for _ in ix]   # all waves (|q| <= 24, m <= 60) at every node
    if fix in ('1','L'): mk[0]=mk[0]*0
    if fix in ('1','R'): mk[-1]=mk[-1]*0
    P=[]
    for x in [fn]+sys.argv[11:]:
        Y=np.load(x); p=Y['p'].copy(); zy=Y['z'] if 'z' in Y else Z['z']; zp=zof(zy,p); k=np.clip(np.searchsorted(nd,zp,side='right')-1,0,len(nd)-2); t=(zp-np.array(nd)[k])/(np.array(nd)[k+1]-np.array(nd)[k]); s=(t>-1e-9)&(t<1+1e-9)&(Y['g']>.01); P.append(np.c_[p[s,:3],k[s],np.clip(t[s],0,1)])
    # part C's box level at W: x on the lattice, psi = 0, node z = 2: P >= (J 24, E 6.5) - eps (eps about .75 there)
    j2=[k for k,z in enumerate(nd) if abs(z-2)<1e-12]; fixed=None
    if j2: k=j2[0]; fixed=(np.array([[0.,0.,0.,min(k,len(nd)-2),0. if k<len(nd)-1 else 1.]]),np.array([{'J':23.4,'E':5.9}[K]]))
    polish(f,K,run,S,None,{},fixed=fixed,rounds=rd,sw=sw,n=n,keep=keep,save=out,mk=mk,a0=a0,p0=np.concatenate(P),seed=int(time.time()),dv=True)
