"""zcheck.py K fit.npz z...: dense grid (216^2 x, 52 psi, random shift) of H - P at the given z inside the cells of the fit (P interpolated)"""
from verify import *
if __name__=='__main__':
    K,fn=sys.argv[1:3]; zs=[float(x) for x in sys.argv[3:]]; Z=np.load(fn); f=Fr(n=N,na=NA); f2=Fr(f.Q,f.M,216,624); nd=Z['z']; rg=np.random.default_rng(5)
    for z in zs:
        k=min(max(int(np.searchsorted(nd,z))-1,0),len(nd)-2); t=(z-nd[k])/(nd[k+1]-nd[k]); a=(1-t)*Z['a'][k]+t*Z['a'][k+1]; o=rg.random(2); g=(f2.H(z,o,K=='E')-f2.ev(a,o)).ravel(); q=f2.pts(z,o)[g.argmax()]
        print('z %.7f (cell %d, t %.4f): grid max H - P %.3f at %s'%(z,k,t,g.max(),np.round(q,4)),flush=True)
        for u in ('x','w'):
            if not (XS[u][2]<z<XS[u][3]): continue
            fx=f.slices(XS[u][0]); h=getx(f,K,z,u); gm=-99
            for i,o in enumerate(XS[u][1]): gm=max(gm,float((np.asarray(h[i])-fx.ev(a,np.array(OF[o])+[.013,.029])).max()))
            print('   slices %s: max H - P %.3f'%(u,gm),flush=True)
