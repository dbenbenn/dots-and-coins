"""recheck.py: recheck G with directions from the whole sector (old: one half only)"""
from lp import *; import lp
setup(65536)
for n,fs in ((15,('run_w15_1.npz','run_p15.npz')),(16,('run_w16_1.npz',))):
    for f in fs:
        z=np.load(f); X=z['X'][:1500]; q=np.load('q15.npz')['q'] if n==15 else z['q']; Y=X*[1,-1]; g=const(n)+feat(X)@q; h=const(n)+feat(Y)@q; print(n,f,'min G %.0f (mirror %.0f), largest difference to the mirror image %.1f, stored t %.0f'%(g.min(),h.min(),abs(g-h).max(),z['t']))
