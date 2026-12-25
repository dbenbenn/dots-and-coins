"""All sets that an open disk of squared radius R = Rn/Rd induces on a finite set U of integer points, for the
quadratic form (a,b,c): |(x,y)|^2 = a x^2 + 2b x y + c y^2 (integers). Exact int64 predicates.
Every face, arc and vertex of the arrangement of circles |v-p|^2=R, p in U, is seen from a vertex v: the disk centered
near v contains I_v (strictly inside) plus the boundary points in an open half-plane (or none)."""
import numpy as np

def traces(U, form, Rn, Rd):
    U = np.asarray(U, dtype=np.int64); n = len(U); a, b, c = form; det = a*c - b*b
    dot = lambda p, q: a*p[..., 0]*q[..., 0] + b*(p[..., 0]*q[..., 1] + p[..., 1]*q[..., 0]) + c*p[..., 1]*q[..., 1]
    W = (n + 63)//64; out = set()
    diff = U[:, None] - U[None]
    D = dot(diff, diff)
    L = np.linalg.cholesky(np.array([[a, b], [b, c]], float)).T   # Cartesian = L @ x
    XY = U @ L.T; r = (Rn/Rd)**.5
    def pack(m):
        return int.from_bytes(np.packbits(m, bitorder='little').tobytes(), 'little')
    for i in range(n):
        js = [j for j in range(i+1, n) if D[i, j]*Rd < 4*Rn]
        tang = [j for j in range(i+1, n) if D[i, j]*Rd == 4*Rn]
        for j in js + tang:
            d = U[j] - U[i]; dd = int(D[i, j]); ps = U[i] - U; qs = U[j] - U; M = ps + qs
            A = dot(ps, qs); C = d[0]*M[:, 1] - d[1]*M[:, 0]       # |v-s|^2 - R = A -+ sqrt(det) t C, t^2=R/dd-1/4
            lhs = 4*dd*Rd*A*A; rhs = det*C*C*(4*Rn - dd*Rd)
            mid = (XY[i] + XY[j])/2; dv = XY[j] - XY[i]; t = max(Rn/Rd/dd - .25, 0)**.5
            for s in ((1,) if j in tang else (1, -1)):
                sg = np.sign(C)*s                                   # value A + s*sqrt(det)*t*C
                # sign of A + sg*sqrt(rhs/(4 dd Rd))
                sa = np.sign(A)
                val = np.where(sg == 0, sa, np.where(sa == 0, np.where(rhs == 0, 0, sg),
                      np.where(sa == sg, sa, np.where(lhs > rhs, sa, np.where(lhs < rhs, sg, 0)))))
                inside = val < 0; bd = np.nonzero(val == 0)[0]
                assert i in bd and j in bd
                I = pack(inside); out.add(I)
                v = mid + s*t*np.array([-dv[1], dv[0]])
                # check orientation and the exact signs against floats
                f = ((XY - v)**2).sum(1) - Rn/Rd
                if np.abs(f[bd]).max() > 1e-6 or (np.sign(f)[np.abs(f) > 1e-6] != val[np.abs(f) > 1e-6]).any():
                    v = mid - s*t*np.array([-dv[1], dv[0]]); f = ((XY - v)**2).sum(1) - Rn/Rd
                    assert np.abs(f[bd]).max() < 1e-6 and (np.sign(f)[np.abs(f) > 1e-6] == val[np.abs(f) > 1e-6]).all()
                e = XY[bd] - v; th = np.arctan2(e[:, 1], e[:, 0])
                cuts = np.sort(np.concatenate([th + np.pi/2, th - np.pi/2]) % (2*np.pi))
                mids = (cuts + np.append(cuts[1:], cuts[0] + 2*np.pi))/2
                gap = np.append(cuts[1:], cuts[0] + 2*np.pi) - cuts
                for m_, g in zip(mids, gap):
                    if g < 1e-7: continue
                    J = e @ np.array([np.cos(m_), np.sin(m_)]) > 0
                    x = I
                    for k in bd[J]: x |= 1 << int(k)
                    out.add(x)
    # a circle meeting no other circle would carry no vertex: only if all other points are >= 2r away
    for i in range(n):
        if all(D[i, j]*Rd >= 4*Rn for j in range(n) if j != i): out.add(1 << i)
    out.discard(0)
    return out

def window(w, h): return [(x, y) for y in range(h) for x in range(w)]
def words(ms, n):
    W = (n + 31)//32
    return np.array([[(m >> (32*k)) & 0xffffffff for k in range(W)] for m in ms], dtype=np.uint32)
