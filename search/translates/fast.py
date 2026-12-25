"""Fast exact f(X) and SLP polish.  min_u max_i d_T(u,x_i) is attained at the MEC center of some lift
assignment, i.e. a midpoint of two lifts or a circumcentre of three; g >= f everywhere, so
f = min over those candidates of g."""
import numpy as np, tor
from scipy.optimize import linprog
E = tor.E
LAT = np.array([a * E[0] + b * E[1] for a in range(-2, 3) for b in range(-2, 3)])
RMAX = 1.25

def lifts(X):
    """for each i: arrays (j, vec) with j > i, vec = lift of x_j - x_i, |vec| < 2*RMAX."""
    n = len(X); out = []
    for i in range(n - 1):
        W = tor.reduce(X[i + 1:] - X[i])                    # [m,2]
        V = W[:, None, :] + LAT[None]                       # [m,25,2]
        ok = (V ** 2).sum(-1) < (2 * RMAX) ** 2
        J = np.broadcast_to(np.arange(i + 1, n)[:, None], ok.shape)[ok]
        out.append((J, V[ok]))
    return out

def g_at(C, X):
    V = tor.nearest_lift(C[:, None, :] - X[None])
    return np.sqrt((V ** 2).sum(-1)).max(1)

def candidates(X):
    """rows: (center[2], r, support indices (i,j,k or -1), support vectors relative to x_i)."""
    Cs, Rs, Sup, Vec = [], [], [], []
    for i, (J, V) in enumerate(lifts(X)):
        if len(J) == 0: continue
        # pairs
        Cs.append(X[i] + V / 2); Rs.append(np.linalg.norm(V, axis=1) / 2)
        Sup.append(np.stack([np.full(len(J), i), J, np.full(len(J), -1)], 1))
        Vec.append(np.concatenate([V, np.zeros_like(V)], 1))
        # triples
        a, b = np.triu_indices(len(J), 1)
        keep = (J[a] != J[b]) & (((V[a] - V[b]) ** 2).sum(1) < (2 * RMAX) ** 2)
        a, b = a[keep], b[keep]
        if len(a) == 0: continue
        P, Q = V[a], V[b]                                    # triangle 0, P, Q
        d = 2 * (P[:, 0] * Q[:, 1] - P[:, 1] * Q[:, 0])
        good = np.abs(d) > 1e-12
        P, Q, d, a, b = P[good], Q[good], d[good], a[good], b[good]
        pp, qq = (P ** 2).sum(1), (Q ** 2).sum(1)
        U = np.stack([(Q[:, 1] * pp - P[:, 1] * qq) / d, (P[:, 0] * qq - Q[:, 0] * pp) / d], 1)
        R = np.linalg.norm(U, axis=1)
        m = R < RMAX
        Cs.append(X[i] + U[m]); Rs.append(R[m])
        Sup.append(np.stack([np.full(m.sum(), i), J[a][m], J[b][m]], 1))
        Vec.append(np.concatenate([P[m], Q[m]], 1))
    return np.concatenate(Cs), np.concatenate(Rs), np.concatenate(Sup), np.concatenate(Vec)

def fval(X, full=False):
    X = tor.reduce(np.asarray(X, float))
    C, R, S, V = candidates(X)
    G = g_at(C, X)
    return (G.min(), (C, R, S, V, G)) if full else G.min()

def rgrad(R, S, V):
    """gradient of each candidate radius w.r.t. its support points (x_i, x_j, x_k), shape [m,3,2]."""
    out = np.zeros((len(R), 3, 2))
    pair = S[:, 2] < 0
    P = V[pair, :2]; nP = np.linalg.norm(P, axis=1)[:, None]
    out[pair, 1] = P / (2 * nP); out[pair, 0] = -P / (2 * nP)
    t = ~pair
    if t.any():
        P, Q = V[t, :2], V[t, 2:]
        def circ(P, Q):
            d = 2 * (P[:, 0] * Q[:, 1] - P[:, 1] * Q[:, 0]); pp, qq = (P**2).sum(1), (Q**2).sum(1)
            return np.hypot((Q[:, 1] * pp - P[:, 1] * qq) / d, (P[:, 0] * qq - Q[:, 0] * pp) / d)
        R0 = circ(P, Q); h = 1e-7; gP = np.zeros_like(P); gQ = np.zeros_like(Q)
        for c in range(2):
            e = np.zeros(2); e[c] = h
            gP[:, c] = (circ(P + e, Q) - R0) / h; gQ[:, c] = (circ(P, Q + e) - R0) / h
        out[t, 1] = gP; out[t, 2] = gQ; out[t, 0] = -(gP + gQ)
    return out

def polish(X, iters=400, delta=0.02, rho=0.02, tol=1e-9):
    X = tor.reduce(np.array(X, float)); n = len(X)
    f, (C, R, S, V, G) = fval(X, True)
    for it in range(iters):
        act = (G <= R + 1e-9) & (R < f + delta)            # valid MEC centers near the minimum
        if not act.any(): break
        Ra, Sa, Va = R[act], S[act], V[act]
        gr = rgrad(Ra, Sa, Va)
        A = np.zeros((len(Ra), 2 * n + 1)); A[:, -1] = 1.0
        for c in range(3):
            idx = Sa[:, c]; ok = idx >= 0
            for d in range(2):
                np.add.at(A, (np.nonzero(ok)[0], 2 * idx[ok] + d), -gr[ok, c, d])
        res = linprog(np.r_[np.zeros(2 * n), -1.0], A_ub=A, b_ub=Ra,
                      bounds=[(-rho, rho)] * (2 * n) + [(None, None)], method='highs')
        if res.status != 0: rho /= 2; continue
        Xn = tor.reduce(X + res.x[:2 * n].reshape(n, 2))
        fn, data = fval(Xn, True)
        if fn > f + tol:
            X, f, (C, R, S, V, G) = Xn, fn, data; rho = min(rho * 1.5, 0.05)
        else:
            rho /= 2
        if rho < 1e-8: break
    return X, f
