"""deficit2.py K fit.npz table z0 z1 z...: rise needed at node z0 of the merged cell [z0, z1] so that P + eps >= env_z + SP (env default .5) at the given z next to W,
env_z = slice psi = 0 of getx(z, 'w') (the largest H over psi in [-2e-3, 2e-3] on the fine grid wps(z), brute force next to W; at z = 2 the stored direction limits);
P taken as the smaller of psi = 0 and psi = 2e-3. Saves deficit2-K.npz with keys need (at z0, per offset grid) and X, for ridge.py."""
from polish import *
if __name__=='__main__':
    K,fn,tb=sys.argv[1:4]; z0,z1=float(sys.argv[4]),float(sys.argv[5]); zs=[float(x) for x in sys.argv[6:]]; SP=float(os.environ.get('SP','.5')); Z=np.load(fn); f=Fr(n=N,na=NA); fx=f.slices([0.,2e-3])
    ep={round(float(l.split('|')[1].split()[1]),7):float(l.split('|')[6]) for l in open(tb) if l.startswith('|') and 'node' not in l}; j0,j1=[int(abs(Z['z']-z).argmin()) for z in (z0,z1)]; e0,e1=ep[round(z0,7)],ep[round(z1,7)]
    offs=[np.array(OF[o])+[.013,.029] for o in XS['w'][1]]; P0=np.stack([fx.ev(Z['a'][j0],o).min(0) for o in offs]); P1=np.stack([fx.ev(Z['a'][j1],o).min(0) for o in offs]); need=np.full(P0.shape,-99.)
    for z in zs:
        t=(z-z0)/(z1-z0); L=np.asarray(getx(f,K,z,'w'))[:,0]; d=(L+SP-((1-t)*(P0+e0)+t*(P1+e1)))/(1-t); need=np.maximum(need,d)
        print('z %.7f (t %.4f): rise needed at %.7f up to %.3f, share > 0 %.4f'%(z,t,z0,d.max(),(d>0).mean()),flush=True)
    X=np.stack([fx.pts(2.0,o).reshape(2,f.n,f.n,4)[0,...,:2] for o in offs]); np.savez('deficit2-%s.npz'%K,need=need,X=X,z0=z0,z1=z1)
