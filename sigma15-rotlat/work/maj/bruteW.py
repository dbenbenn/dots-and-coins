"""bruteW.py K fit.npz table z o s i j: at the grid point (offset o, i, j) of a 'w' slice s, H by brute force (hp 23040) on the psi grid wps(z) within +-2e-3 of the slice angle,
against P + eps interpolated in the fit's cell"""
from polish import *
if __name__=='__main__':
    K,fn,tb=sys.argv[1:4]; z=float(sys.argv[4]); o,s,i,j=map(int,sys.argv[5:9]); Z=np.load(fn); f=Fr(n=N,na=NA); nd=Z['z']
    ep={round(float(l.split('|')[1].split()[1]),7):float(l.split('|')[6]) for l in open(tb) if l.startswith('|') and 'node' not in l}; e=np.array([ep[round(float(x),7)] for x in nd])
    k=min(max(int(np.searchsorted(nd,z))-1,0),len(nd)-2); t=(z-nd[k])/(nd[k+1]-nd[k]); a=(1-t)*Z['a'][k]+t*Z['a'][k+1]; et=(1-t)*e[k]+t*e[k+1]
    X=f.pts(z,np.array(OF[o])+[.013,.029]).reshape(len(f.ps),f.n,f.n,4)[0,i,j,:2]
    ps0=XS['w'][0][s]; W=wps(z); W=W[(W>=ps0-2e-3-1e-12)&(W<=ps0+2e-3)]; q=np.c_[np.tile(X,(len(W),1)),W,np.full(len(W),z)]
    hb=hp(q,23040)[:,1 if K=='E' else 0]; hc=Hpt(q,K=='E'); P=f.at(a,q[:,:3])+et; g=hb-P; m=g.argmax()
    print('%s z %.7f x %s: brute max H - (P + eps) %.3f at psi %.2e (H %.3f, hcell %.3f, P + eps %.3f); hcell max gap %.3f'%(K,z,np.round(X,4),g[m],W[m],hb[m],hc[m],P[m],(np.minimum(hc,hb+.003)-P).max()),flush=True)
