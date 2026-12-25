"""Independent numerical look at check.cpp: the smallest largest distance to a disk center over 12 million random poses of
the densest packing, then local minimization from the best ones. A value above 1 means no pose found covers the points.

usage: poses.py FILE   ("x y" per line)
"""
import sys
import numpy as np
from scipy.optimize import minimize

if len(sys.argv) != 2:
    sys.exit(__doc__)
P = np.loadtxt(sys.argv[1])
S3 = 3 ** .5


def f(angle, a, b):
    """largest distance of a point to the packing, for arrays of poses (angle, shift a (2, 0) + b (1, sqrt 3))"""
    c, s = np.cos(angle)[:, None], np.sin(angle)[:, None]
    x = c * P[:, 0] - s * P[:, 1] + (2 * a + b)[:, None]
    y = s * P[:, 0] + c * P[:, 1] + (S3 * b)[:, None]
    best = np.full(x.shape, 9.)
    for dj in (-1, 0, 1):
        j = np.round(y / S3) + dj
        best = np.minimum(best, np.hypot(x - j - 2 * np.round((x - j) / 2), y - S3 * j))
    return best.max(1)


rng = np.random.default_rng(0)
C = []
for _ in range(60):
    q = rng.random((200000, 3)) * [np.pi / 3, 1, 1]
    v = f(*q.T)
    C += [(v[k], q[k]) for k in np.argsort(v)[:10]]
C.sort(key=lambda t: t[0])
print('best of 12M random poses', C[0][0])
g = lambda z: f(*[np.array([t]) for t in z])[0]
opt = dict(xatol=1e-9, fatol=1e-10, maxiter=2000)
print('after local minimization ', min(minimize(g, q, method='Nelder-Mead', options=opt).fun for _, q in C[:300]))
