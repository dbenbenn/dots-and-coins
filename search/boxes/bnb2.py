"""Branch and bound, version 2: every n-point set on T = R^2/L (L = Z(2,0) + Z(1,sqrt3)) has u with d_T(u,x) < 1.

Coordinates (x, t) with Cartesian point (x, sqrt3 t); fundamental domain [0,2) x [0,1) (rows of L tile it).
Lattice vector i(2,0) + j(1,sqrt3) = (2i+j, j) in (x,t).  |(x,t)|^2 = x^2 + 3 t^2.
Integer grid: X = x S/2, T = t S (S = 2^LMAX), so |.|^2 = (4X^2 + 3T^2)/S^2.

Normalisation: a closest pair (torus distance delta) is translated to x_1 = 0, x_2, and rotated/reflected by
the point group D6 of L so that x_2 lies in the sector 0 <= theta <= 30 deg.  Then every pair is >= delta apart.
Points 3..n are unordered (Morton order).  Index 0 below is x_2, indices 1..m-1 are x_3..x_n (m = n - 1).

A box is CERTIFIED by u on the grid 1/SU (SU = 2^(LMAX+UE)) and integer lifts with every corner of every cell
strictly inside the unit disk about u (exact int64).  A box is PRUNED (prototype: float with 1e-9 margin) if
x_2's cell misses the sector, or some pair is surely closer than |x_2|.
"""
import numpy as np, numba as nb, math, sys, time, json

LMAX = 15
S = 1 << LMAX
UE = 8
SU = 1 << (LMAX + UE)
SQ3 = math.sqrt(3.0)
TAN30 = 1.0 / SQ3


@nb.njit(cache=True)
def morton(a, b, L):
    c = 0
    for k in range(L):
        c |= ((a >> k) & 1) << (2 * k) | ((b >> k) & 1) << (2 * k + 1)
    return c


@nb.njit(cache=True)
def order_ok(Lv, Av, Bv, m):
    cur = -1
    for i in range(1, m):
        sh = 2 * (LMAX - Lv[i])
        mc = morton(Av[i], Bv[i], Lv[i])
        lo = mc << sh
        hi = ((mc + 1) << sh) - 1
        if cur < lo:
            cur = lo
        if cur > hi:
            return False
    return True


@nb.njit(cache=True)
def cellbox(L, A, B):
    """(x0, t0, wx, wt) of the cell in (x,t)."""
    h = 1.0 / (1 << L)
    return 2.0 * A * h, B * h, 2.0 * h, h


@nb.njit(cache=True)
def nearest_lift(dx, dt):
    """lattice (i, j) minimizing |(dx, dt) - (2i+j, j)| in the metric x^2 + 3 t^2."""
    fj = math.floor(dt)
    best, bi, bj = 1e18, 0, 0
    for jj in range(-1, 3):
        j = fj + jj
        ri = (dx - j) / 2.0
        fi = math.floor(ri)
        for ii in range(-1, 3):
            i = fi + ii
            x, y = dx - 2 * i - j, dt - j
            n2 = x * x + 3 * y * y
            if n2 < best:
                best, bi, bj = n2, i, j
    return bi, bj


@nb.njit(cache=True)
def mec(P, k):
    cx, cy, r2 = P[0, 0], P[0, 1], 0.0
    for i in range(1, k):
        dx, dy = P[i, 0] - cx, P[i, 1] - cy
        if dx * dx + dy * dy <= r2 * (1 + 1e-12):
            continue
        cx, cy, r2 = P[i, 0], P[i, 1], 0.0
        for j in range(i):
            dx, dy = P[j, 0] - cx, P[j, 1] - cy
            if dx * dx + dy * dy <= r2 * (1 + 1e-12):
                continue
            cx, cy = (P[i, 0] + P[j, 0]) / 2, (P[i, 1] + P[j, 1]) / 2
            r2 = ((P[i, 0] - cx) ** 2 + (P[i, 1] - cy) ** 2)
            for l in range(j):
                dx, dy = P[l, 0] - cx, P[l, 1] - cy
                if dx * dx + dy * dy <= r2 * (1 + 1e-12):
                    continue
                ax, ay, bx, by, qx, qy = P[i, 0], P[i, 1], P[j, 0], P[j, 1], P[l, 0], P[l, 1]
                bx -= ax; by -= ay; qx -= ax; qy -= ay
                d = 2 * (bx * qy - by * qx)
                bb, qq = bx * bx + by * by, qx * qx + qy * qy
                if abs(d) <= 1e-9 * (bb + qq):
                    pq = (bx - qx) ** 2 + (by - qy) ** 2
                    if bb >= qq and bb >= pq:
                        cx, cy, r2 = ax + bx / 2, ay + by / 2, bb / 4
                    elif qq >= pq:
                        cx, cy, r2 = ax + qx / 2, ay + qy / 2, qq / 4
                    else:
                        cx, cy, r2 = ax + (bx + qx) / 2, ay + (by + qy) / 2, pq / 4
                    continue
                ox = (qy * bb - by * qq) / d
                oy = (bx * qq - qx * bb) / d
                cx, cy, r2 = ax + ox, ay + oy, ox * ox + oy * oy
    return cx, cy, math.sqrt(r2)


@nb.njit(cache=True)
def exact_lifts(Lv, Av, Bv, m, ux, ut, LI, LJ):
    """u = (ux, ut) in (x,t); integer check of all corners on grid SU: 4 dX^2 + 3 dT^2 < SU^2 with X = x SU/2."""
    U0 = np.int64(round(ux * SU / 2)); U1 = np.int64(round(ut * SU))
    lim = np.int64(SU) * np.int64(SU)
    half = np.int64(SU // 2)
    for i in range(m + 1):
        if i == m:
            qx0, qt0, hh = np.int64(0), np.int64(0), np.int64(0)
        else:
            sh = LMAX + UE - Lv[i]
            qx0, qt0, hh = np.int64(Av[i]) << sh, np.int64(Bv[i]) << sh, np.int64(1) << sh
        lx = (2 * np.int64(LI[i]) + np.int64(LJ[i])) * half
        lt = np.int64(LJ[i]) * SU
        for s_ in range(4):
            # x-extent of a cell is 2h -> in X units hh (since X = x SU/2); t-extent h -> hh
            d0 = U0 - (qx0 + (s_ & 1) * hh + lx)
            d1 = U1 - (qt0 + (s_ >> 1) * hh + lt)
            if 4 * d0 * d0 + 3 * d1 * d1 >= lim:
                return False
    return True


@nb.njit(cache=True)
def try_cert1(Lv, Av, Bv, m, ux, ut, LI, LJ, P, cellof):
    best_r = 1e18; best_sup = -2; bux, but = ux, ut
    for rnd in range(8):
        i0, j0 = nearest_lift(ux, ut)
        LI[m], LJ[m] = i0, j0
        k = 0
        P[k, 0], P[k, 1] = 2 * i0 + j0, SQ3 * j0; cellof[k] = m; k += 1
        for i in range(m):
            x0, t0, wx, wt = cellbox(Lv[i], Av[i], Bv[i])
            li, lj = nearest_lift(ux - x0 - wx / 2, ut - t0 - wt / 2)
            LI[i], LJ[i] = li, lj
            for s in range(4):
                P[k, 0] = x0 + (s & 1) * wx + 2 * li + lj
                P[k, 1] = SQ3 * (t0 + (s >> 1) * wt + lj)
                cellof[k] = i; k += 1
        cx, cy, r = mec(P, k)
        nx, nt = cx, cy / SQ3
        if r < 1.0 and exact_lifts(Lv, Av, Bv, m, nx, nt, LI, LJ):
            return 1, r, nx, nt, -2
        if r < best_r - 1e-15:
            best_r, bux, but = r, nx, nt
            sup, sh = -2, -1.0
            for t in range(k):
                d = math.sqrt((P[t, 0] - cx) ** 2 + (P[t, 1] - cy) ** 2)
                if d > r - 1e-9:
                    c = cellof[t]
                    if c < m:
                        hs = 1.0 / (1 << Lv[c])
                        if hs > sh:
                            sh, sup = hs, c
            best_sup = sup
            ux, ut = nx, nt
        else:
            break
    return 0, best_r, bux, but, best_sup


@nb.njit(cache=True)
def try_cert(Lv, Av, Bv, m, ux, ut, LI, LJ, P, cellof, deep):
    if not (math.isfinite(ux) and math.isfinite(ut)):
        ux, ut = 0.5, 0.5
    ok, br, bux, but, bsup = try_cert1(Lv, Av, Bv, m, ux, ut, LI, LJ, P, cellof)
    if ok or not deep:
        return ok, br, bux, but, bsup
    if not (math.isfinite(br) and math.isfinite(bux) and math.isfinite(but)):
        br = 1e18
    GX, GT, K = 32, 16, 4
    topv = np.full(K, 1e18); topx = np.zeros(K); topt = np.zeros(K)
    for gx in range(GX):
        for gt in range(GT):
            sx, st = 2.0 * (gx + 0.5) / GX, (gt + 0.5) / GT
            li, lj = nearest_lift(sx, st)
            x, y = sx - 2 * li - lj, st - lj
            worst = x * x + 3 * y * y
            for i in range(m):
                x0, t0, wx, wt = cellbox(Lv[i], Av[i], Bv[i])
                cx_, ct_ = x0 + wx / 2, t0 + wt / 2
                li, lj = nearest_lift(sx - cx_, st - ct_)
                x, y = sx - cx_ - 2 * li - lj, st - ct_ - lj
                dd = math.sqrt(x * x + 3 * y * y) + 0.5 * math.sqrt(wx * wx + 3 * wt * wt)
                dd = dd * dd
                if dd > worst:
                    worst = dd
                    if worst > topv[K - 1]:
                        break
            if worst < topv[K - 1]:
                p = K - 1
                while p > 0 and topv[p - 1] > worst:
                    topv[p] = topv[p - 1]; topx[p] = topx[p - 1]; topt[p] = topt[p - 1]
                    p -= 1
                topv[p] = worst; topx[p] = sx; topt[p] = st
    for t in range(K):
        if topv[t] < 1e17:
            ok, r, a, b, sup = try_cert1(Lv, Av, Bv, m, topx[t], topt[t], LI, LJ, P, cellof)
            if ok:
                return 1, r, a, b, sup
            if r < br and math.isfinite(a) and math.isfinite(b):
                br, bux, but, bsup = r, a, b, sup
    return 0, br, bux, but, bsup


@nb.njit(cache=True)
def fits(L, A, B, ux, ut):
    """float test: the whole cell within distance < 1 of u (lift nearest the cell center)."""
    x0, t0, wx, wt = cellbox(L, A, B)
    li, lj = nearest_lift(ux - x0 - wx / 2, ut - t0 - wt / 2)
    for s in range(4):
        dx = ux - (x0 + (s & 1) * wx + 2 * li + lj); dt = ut - (t0 + (s >> 1) * wt + lj)
        if dx * dx + 3 * dt * dt >= 1.0:
            return False
    return True


@nb.njit(cache=True)
def choose_split(Lv, Av, Bv, m, nx, nt, sup, rule):
    """rule 0: a largest cell, the support cell among ties.  rule 2: a largest cell among those that do not
    fit the best u found (support among ties); all fit -> rule 0."""
    c = -1; bl = 99
    if rule == 2:
        for i in range(m):
            if Lv[i] < bl and not fits(Lv[i], Av[i], Bv[i], nx, nt):
                bl, c = Lv[i], i
        if c >= 0:
            if sup >= 0 and Lv[sup] == bl:
                c = sup
            return c, bl
    for i in range(m):
        if Lv[i] < bl:
            bl, c = Lv[i], i
    if sup >= 0 and Lv[sup] == bl:
        c = sup
    return c, bl


@nb.njit(cache=True)
def rect_min_norm(x0, t0, wx, wt):
    """min over the rectangle of x^2 + 3 t^2 (no wrap)."""
    x = 0.0 if x0 <= 0.0 <= x0 + wx else min(abs(x0), abs(x0 + wx))
    t = 0.0 if t0 <= 0.0 <= t0 + wt else min(abs(t0), abs(t0 + wt))
    return x * x + 3 * t * t


@nb.njit(cache=True)
def pair_max2(xa, ta, wxa, wta, xb, tb, wxb, wtb):
    """an upper bound on the squared torus distance between any point of cell a and any point of cell b:
    max corner distance with the lift of b nearest a's center."""
    li, lj = nearest_lift(xa + wxa / 2 - xb - wxb / 2, ta + wta / 2 - tb - wtb / 2)
    ox, ot = xb + 2 * li + lj, tb + lj
    dx = max(abs(xa + wxa - ox), abs(ox + wxb - xa))
    dt = max(abs(ta + wta - ot), abs(ot + wtb - ta))
    return dx * dx + 3 * dt * dt


@nb.njit(cache=True)
def prune_geom(Lv, Av, Bv, m):
    """True if no normalised configuration lies in the box."""
    x0, t0, wx, wt = cellbox(Lv[0], Av[0], Bv[0])
    # x_2 in the sector 0 <= theta <= 30 deg near the origin, |x_2| <= 1 (Cartesian y = sqrt3 t):
    # cell misses sector if all of it has y < 0 (impossible here, t >= 0) or y > x tan30, i.e. sqrt3 t > x/sqrt3,
    # i.e. 3 t > x: the whole cell has 3 t0 > x0 + wx.  Also |x_2| <= 1 needs x0^2 + 3 t0^2 <= 1.
    if 3 * t0 > x0 + wx + 1e-12:
        return True
    dmin2 = rect_min_norm(x0, t0, wx, wt)
    if dmin2 > 1.0:
        return True
    # every other point is at least |x_2| from 0, from x_2 and from each other
    for i in range(1, m):
        xi, ti, wxi, wti = cellbox(Lv[i], Av[i], Bv[i])
        if pair_max2(0.0, 0.0, 0.0, 0.0, xi, ti, wxi, wti) < dmin2 - 1e-9:
            return True
        if pair_max2(x0, t0, wx, wt, xi, ti, wxi, wti) < dmin2 - 1e-9:
            return True
        for j in range(1, i):
            xj, tj, wxj, wtj = cellbox(Lv[j], Av[j], Bv[j])
            if pair_max2(xi, ti, wxi, wti, xj, tj, wxj, wtj) < dmin2 - 1e-9:
                return True
    return False


@nb.njit(cache=True)
def solve(m, Lv, Av, Bv, ux, ut, stats, maxnodes, hist, rule):
    """stats: [nodes, certified, pruned_order, failed_at_LMAX, maxdepth, pruned_geom, deep_calls]."""
    depth_max = m * LMAX + 2
    stL = np.zeros((depth_max, m), np.int64); stA = np.zeros((depth_max, m), np.int64)
    stB = np.zeros((depth_max, m), np.int64)
    stU = np.zeros((depth_max, 2)); stChild = np.zeros(depth_max, np.int64); stCell = np.zeros(depth_max, np.int64)
    LI = np.zeros(m + 1, np.int64); LJ = np.zeros(m + 1, np.int64)
    P = np.zeros((4 * m + 1, 2)); cellof = np.zeros(4 * m + 1, np.int64)
    d = 0
    stL[0, :] = Lv; stA[0, :] = Av; stB[0, :] = Bv; stU[0, 0], stU[0, 1] = ux, ut
    stChild[0] = -1
    while d >= 0:
        if stats[0] >= maxnodes:
            return
        if stChild[d] == -1:
            stats[0] += 1
            if d > stats[4]:
                stats[4] = d
            if not order_ok(stL[d], stA[d], stB[d], m):
                stats[2] += 1; d -= 1; continue
            if prune_geom(stL[d], stA[d], stB[d], m):
                stats[5] += 1; d -= 1; continue
            ok, r, nx, nt, sup = try_cert(stL[d], stA[d], stB[d], m, stU[d, 0], stU[d, 1], LI, LJ, P, cellof, False)
            if not ok:
                stats[6] += 1
                ok, r, nx, nt, sup = try_cert(stL[d], stA[d], stB[d], m, stU[d, 0], stU[d, 1], LI, LJ, P, cellof, True)
            if ok:
                stats[1] += 1
                if d < hist.shape[0]:
                    hist[d] += 1
                d -= 1; continue
            c, bl = choose_split(stL[d], stA[d], stB[d], m, nx, nt, sup, rule)
            if bl >= LMAX:
                stats[3] += 1; d -= 1; continue
            stCell[d] = c; stChild[d] = 0
            stU[d, 0], stU[d, 1] = nx, nt
        if stChild[d] >= 4:
            d -= 1; continue
        ch = stChild[d]; stChild[d] += 1; c = stCell[d]
        stL[d + 1, :] = stL[d]; stA[d + 1, :] = stA[d]; stB[d + 1, :] = stB[d]
        stL[d + 1, c] = stL[d, c] + 1
        stA[d + 1, c] = 2 * stA[d, c] + (ch & 1); stB[d + 1, c] = 2 * stB[d, c] + (ch >> 1)
        stU[d + 1] = stU[d]; stChild[d + 1] = -1
        d += 1


def run(n, maxnodes=10**9, rule=0):
    m = n - 1
    stats = np.zeros(7, np.int64); hist = np.zeros(200, np.int64)
    t = time.time()
    solve(m, np.zeros(m, np.int64), np.zeros(m, np.int64), np.zeros(m, np.int64), 0.5, 0.5, stats, maxnodes, hist, rule)
    return dict(n=n, nodes=int(stats[0]), certified=int(stats[1]), pruned_order=int(stats[2]), pruned_geom=int(stats[5]),
                failed=int(stats[3]), maxdepth=int(stats[4]), deep_calls=int(stats[6]), secs=round(time.time() - t, 1),
                complete=bool(stats[0] < maxnodes))


if __name__ == '__main__':
    mx = int(float(sys.argv[1])); rule = int(sys.argv[2])
    for n in map(int, sys.argv[3:]):
        print(json.dumps(dict(rule=rule, **run(n, maxnodes=mx, rule=rule))), flush=True)
