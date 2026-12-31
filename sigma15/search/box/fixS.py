"""fixS.py T.pt [...] : correct the side term in T.pt.side.npz at distances < .6: the difference to converged values (sub-bands x16) at 64 distances, interpolated in log r"""
import sys; sys.path.insert(0,'box'); import numpy as np,phi,torch
z=np.load(sys.argv[1]+'.side.npz'); g,s=z['g'],z['s'].copy(); r=np.exp(np.linspace(np.log(.001),np.log(.6),64)); i=np.unique([abs(g-x).argmin() for x in r]); h=(i[1:]+i[:-1])//2; h=h[::4]
f=lambda j:phi.one_side(g[j],64,1024,16,3)-phi.one_side(g[j],64,4096,2,2); e=f(i); t=f(h); p=np.interp(np.log(g[h]),np.log(g[i]),e); print('correction at',dict(zip(g[i][::7].round(4),e[::7].round(3)))); print('interpolation error, 16 test distances: max %.4f'%abs(p-t).max(),' at the end .6: %.4f'%e[-1])
m=g<.6; s[m]+=np.interp(np.log(g[m]),np.log(g[i]),e)
for x in sys.argv[1:]: np.savez(x+'.side.npz',g=g,s=s,c=z['c'])
