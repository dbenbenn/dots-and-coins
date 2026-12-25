"""Translation limit of the densest packing S (Bundo-Nakai Appendix C question).
X lies in a translate of S iff the open torus disks B_T(x,1) (x in X) share a point, i.e.
f(X) = min_u max_x d_T(u,x) < 1.  N = least n with some n-set having f >= 1  (paper: 13 <= N <= 18).
Torus R^2/L, L = Z(2,0)+Z(1,sqrt3).  Coordinates: plain Cartesian; reduce mod L."""
import numpy as np, itertools, math
S3 = math.sqrt(3)
E = np.array([[2.0, 0.0], [1.0, S3]])          # rows e1, e2
EINV = np.linalg.inv(E.T)                      # cart -> (a,b)
OFFS = np.array([a * E[0] + b * E[1] for a in (-1, 0, 1) for b in (-1, 0, 1)])  # 9 lattice vectors

def reduce(w):
    """w[...,2] -> representative in the fundamental parallelogram."""
    ab = w @ EINV.T
    ab -= np.floor(ab)
    return ab @ E

def nearest_lift(w):
    """w[...,2] (difference vectors) -> vector to nearest lattice translate (shape [...,2])."""
    r = reduce(w)[..., None, :] - OFFS             # [...,9,2]
    d2 = (r ** 2).sum(-1)
    k = d2.argmin(-1)
    return np.take_along_axis(r, k[..., None, None], -2)[..., 0, :]

def grid(m):
    a, b = np.meshgrid((np.arange(m) + .5) / m, (np.arange(m) + .5) / m)
    return np.stack([a.ravel(), b.ravel()], 1) @ E

def gvals(U, X):
    """g(u) = max_x d_T(u,x) on points U; also argmax index and the displacement vector."""
    V = nearest_lift(U[:, None, :] - X[None, :, :])  # [K,n,2]  u - x lifted
    D = np.sqrt((V ** 2).sum(-1))
    i = D.argmax(1)
    return D[np.arange(len(U)), i], i, V[np.arange(len(U)), i]

def f_exact(X, verbose=False):
    """f(X) = min over lift choices (x_0 fixed) of MEC radius; lifts pruned to pairwise dist < 2.3."""
    X = reduce(np.asarray(X, float))
    n = len(X)
    cands = []
    for i in range(1, n):
        w = X[i] - X[0]
        base = nearest_lift(w[None])[0] + X[0]         # lift nearest x0
        L = [base + a * E[0] + b * E[1] for a in range(-2, 3) for b in range(-2, 3)]
        cands.append([p for p in L if np.linalg.norm(p - X[0]) < 2 * 1.16])
    best = [math.inf, None]
    def rec(chosen, i):
        if i == n - 1:
            r = mec(chosen)
            if r < best[0]: best[0], best[1] = r, list(chosen)
            return
        for p in cands[i]:
            if all(np.linalg.norm(p - q) < 2 * 1.16 for q in chosen):
                # lower bound prune: half the max pairwise distance
                if max(np.linalg.norm(p - q) for q in chosen) / 2 >= best[0]: continue
                chosen.append(p); rec(chosen, i + 1); chosen.pop()
    rec([X[0]], 0)
    return best[0], best[1]

def mec(P):
    """minimum enclosing circle radius (Welzl, iterative-ish small n)."""
    P = [tuple(p) for p in P]
    import random
    random.Random(0).shuffle(P)
    def circ2(a, b):
        c = ((a[0]+b[0])/2, (a[1]+b[1])/2); return c, math.dist(a, c)
    def circ3(a, b, c):
        ax, ay = a; bx, by = b; cx, cy = c
        d = 2 * (ax*(by-cy) + bx*(cy-ay) + cx*(ay-by))
        if abs(d) < 1e-15: return None
        ux = ((ax*ax+ay*ay)*(by-cy) + (bx*bx+by*by)*(cy-ay) + (cx*cx+cy*cy)*(ay-by)) / d
        uy = ((ax*ax+ay*ay)*(cx-bx) + (bx*bx+by*by)*(ax-cx) + (cx*cx+cy*cy)*(bx-ax)) / d
        return (ux, uy), math.dist((ux, uy), a)
    inside = lambda C, p: math.dist(C[0], p) <= C[1] + 1e-12
    C = ((P[0][0], P[0][1]), 0.0)
    for i in range(1, len(P)):
        if inside(C, P[i]): continue
        C = (P[i], 0.0)
        for j in range(i):
            if inside(C, P[j]): continue
            C = circ2(P[i], P[j])
            for k in range(j):
                if inside(C, P[k]): continue
                C3 = circ3(P[i], P[j], P[k])
                if C3: C = C3
    return C[1]

def appendix_c():
    base = [(709,0),(0,397),(0,460),(305,156),(936,292),(554,405)]
    return np.array(sorted({(sx*x/1000, S3*sy*y/1000) for x,y in base for sx in (1,-1) for sy in (1,-1)}))

def optimize(n, seed, steps=3000, m=70, T=1.03, lr=0.01, X0=None):
    rng = np.random.default_rng(seed)
    X = rng.random((n, 2)) @ E if X0 is None else X0.copy()
    U = grid(m)
    mo, v = np.zeros_like(X), np.zeros_like(X)
    for t in range(1, steps + 1):
        Uj = U + (rng.random(2) - .5) @ E / m           # jitter grid
        g, i, V = gvals(Uj, X)
        bad = g < T
        w = (T - g[bad])                                 # loss sum w^2 ; d g/d x_i = -V/|V|
        G = np.zeros_like(X)
        np.add.at(G, i[bad], (2 * w)[:, None] * (V[bad] / np.maximum(g[bad], 1e-9)[:, None]))
        # minimizing loss: dloss/dx = -2w * dg/dx = -2w*(-V/|V|) = 2w V/|V|
        mo = .9 * mo + .1 * G; v = .999 * v + .001 * G * G
        X -= lr * (mo / (1 - .9 ** t)) / (np.sqrt(v / (1 - .999 ** t)) + 1e-8)
        if t % 500 == 0: lr *= 0.7
    X = reduce(X)
    gfine, _, _ = gvals(grid(300), X)
    return X, float(gfine.min())

def expand(P, kinds):
    """kinds: 'g' generic (4 images), 'x' on x-axis (±a,0), 'y' on y-axis (0,±b), 'o' fixed point.
    Returns X and a list of (point index, rep index, sx, sy)."""
    X, M = [], []
    for r, (p, k) in enumerate(zip(P, kinds)):
        imgs = {'g': [(1,1),(1,-1),(-1,1),(-1,-1)], 'x': [(1,1),(-1,1)], 'y': [(1,1),(1,-1)], 'o': [(1,1)]}[k]
        for sx, sy in imgs:
            X.append((sx * p[0], sy * p[1])); M.append((r, sx, sy))
    return np.array(X), M

def optimize_sym(kinds, seed, steps=3000, m=70, T=1.03, lr=0.01, P0=None):
    rng = np.random.default_rng(seed)
    P = rng.random((len(kinds), 2)) * [2.0, S3] - [1.0, S3/2] if P0 is None else np.array(P0, float)
    for r, k in enumerate(kinds):
        if k in 'xo': P[r, 1] = 0
        if k in 'yo': P[r, 0] = 0
    mask = np.array([[k not in 'yo', k not in 'xo'] for k in kinds], float)
    U = grid(m); mo, v = np.zeros_like(P), np.zeros_like(P)
    for t in range(1, steps + 1):
        X, M = expand(P, kinds)
        Uj = U + (rng.random(2) - .5) @ E / m
        g, i, V = gvals(Uj, X)
        bad = g < T; w = T - g[bad]
        G = np.zeros_like(X)
        np.add.at(G, i[bad], (2 * w)[:, None] * (V[bad] / np.maximum(g[bad], 1e-9)[:, None]))
        GP = np.zeros_like(P)
        for j, (r, sx, sy) in enumerate(M): GP[r] += G[j] * [sx, sy]
        GP *= mask
        mo = .9 * mo + .1 * GP; v = .999 * v + .001 * GP * GP
        P -= lr * (mo / (1 - .9 ** t)) / (np.sqrt(v / (1 - .999 ** t)) + 1e-8)
        if t % 500 == 0: lr *= 0.7
    X, _ = expand(P, kinds)
    gfine, _, _ = gvals(grid(300), reduce(X))
    return X, P, float(gfine.min())
