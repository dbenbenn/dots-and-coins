"""wcheck.py K fit.npz table z...: next to W, the 'w' slices (psi = 0, .004, ..., .024; each the largest H over +-2e-3 in psi on the fine grid wps(z),
brute force within 1e-3 of W; at z = 2 the limits over all directions) against P + eps interpolated in the cells of the fit (eps from the table, linear)"""
from polish import *
if __name__=='__main__':
    K,fn,tb=sys.argv[1:4]; zs=[float(x) for x in sys.argv[4:]]; Z=np.load(fn); f=Fr(n=N,na=NA); fx=f.slices(XS['w'][0]); nd=Z['z']
    ep={round(float(l.split('|')[1].split()[1]),7):float(l.split('|')[6]) for l in open(tb) if l.startswith('|') and 'node' not in l}; e=np.array([ep[round(float(z),7)] for z in nd])
    for z in zs:
        k=min(max(int(np.searchsorted(nd,z))-1,0),len(nd)-2); t=(z-nd[k])/(nd[k+1]-nd[k]); a=(1-t)*Z['a'][k]+t*Z['a'][k+1]; et=(1-t)*e[k]+t*e[k+1]; h=np.asarray(getx(f,K,z,'w')); gm=-99
        for i,o in enumerate(XS['w'][1]):
            g=h[i]-(fx.ev(a,np.array(OF[o])+[.013,.029])+et); j=np.unravel_index(g.argmax(),g.shape)
            if g.max()>gm: gm=float(g.max()); at=(o,)+tuple(int(x) for x in j)
        print('z %.7f (t %.4f, eps %.3f): largest H - (P + eps) on the w slices %.3f  [offset, slice, i, j] %s'%(z,t,et,gm,at),flush=True)
