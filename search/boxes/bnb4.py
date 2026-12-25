"""B&B v4 = v2 with binary splits.  A cell has K splits: Lx = ceil(K/2) halvings in x, Lt = floor(K/2) in t;
(x0, t0) = (2A/2^Lx, B/2^Lt), size (2/2^Lx, 1/2^Lt).  Split K even -> halve x, K odd -> halve t.
Unordered points 3..n: interleaved key (x bit, t bit, x bit, ...) from the coarsest level, nondecreasing."""
import numpy as np, numba as nb, math, sys, time, json
from bnb2 import mec, nearest_lift, rect_min_norm, pair_max2, SQ3

LMAX = 15
KMAX = 2 * LMAX
UE = 8
SU = 1 << (LMAX + UE)


@nb.njit(cache=True)
def cellbox(K, A, B):
    Lx = (K + 1) >> 1; Lt = K >> 1
    hx = 1.0 / (1 << Lx); ht = 1.0 / (1 << Lt)
    return 2.0 * A * hx, B * ht, 2.0 * hx, ht


@nb.njit(cache=True)
def key(K, A, B):
    Lx = (K + 1) >> 1; Lt = K >> 1
    c = 0
    for j in range(Lx):
        c = (c << 1) | ((A >> (Lx - 1 - j)) & 1)
        if j < Lt:
            c = (c << 1) | ((B >> (Lt - 1 - j)) & 1)
    return c


@nb.njit(cache=True)
def order_ok(Kv, Av, Bv, m):
    cur = -1
    for i in range(1, m):
        sh = KMAX - Kv[i]
        c = key(Kv[i], Av[i], Bv[i])
        lo = c << sh; hi = ((c + 1) << sh) - 1
        if cur < lo:
            cur = lo
        if cur > hi:
            return False
    return True


@nb.njit(cache=True)
def exact_lifts(Kv, Av, Bv, m, ux, ut, LI, LJ):
    U0 = np.int64(round(ux * SU / 2)); U1 = np.int64(round(ut * SU))
    lim = np.int64(SU) * np.int64(SU); half = np.int64(SU // 2)
    for i in range(m + 1):
        if i == m:
            qx0 = qt0 = hx = ht = np.int64(0)
        else:
            Lx = (Kv[i] + 1) >> 1; Lt = Kv[i] >> 1
            sx = LMAX + UE - Lx; st = LMAX + UE - Lt
            qx0, hx = np.int64(Av[i]) << sx, np.int64(1) << sx
            qt0, ht = np.int64(Bv[i]) << st, np.int64(1) << st
        lx = (2 * np.int64(LI[i]) + np.int64(LJ[i])) * half
        lt = np.int64(LJ[i]) * SU
        for s_ in range(4):
            d0 = U0 - (qx0 + (s_ & 1) * hx + lx)
            d1 = U1 - (qt0 + (s_ >> 1) * ht + lt)
            if 4 * d0 * d0 + 3 * d1 * d1 >= lim:
                return False
    return True


@nb.njit(cache=True)
def try_cert1(Kv, Av, Bv, m, ux, ut, LI, LJ, P, cellof):
    best_r = 1e18; best_sup = -2; bux, but = ux, ut
    for rnd in range(8):
        i0, j0 = nearest_lift(ux, ut)
        LI[m], LJ[m] = i0, j0
        k = 0
        P[k, 0], P[k, 1] = 2 * i0 + j0, SQ3 * j0; cellof[k] = m; k += 1
        for i in range(m):
            x0, t0, wx, wt = cellbox(Kv[i], Av[i], Bv[i])
            li, lj = nearest_lift(ux - x0 - wx / 2, ut - t0 - wt / 2)
            LI[i], LJ[i] = li, lj
            for s in range(4):
                P[k, 0] = x0 + (s & 1) * wx + 2 * li + lj
                P[k, 1] = SQ3 * (t0 + (s >> 1) * wt + lj)
                cellof[k] = i; k += 1
        cx, cy, r = mec(P, k)
        nx, nt = cx, cy / SQ3
        if r < 1.0 and exact_lifts(Kv, Av, Bv, m, nx, nt, LI, LJ):
            return 1, r, nx, nt, -2
        if r < best_r - 1e-15:
            best_r, bux, but = r, nx, nt
            sup, sk = -2, 999
            for t in range(k):
                d = math.sqrt((P[t, 0] - cx) ** 2 + (P[t, 1] - cy) ** 2)
                if d > r - 1e-9:
                    c = cellof[t]
                    if c < m and Kv[c] < sk:
                        sk, sup = Kv[c], c
            best_sup = sup
            ux, ut = nx, nt
        else:
            break
    return 0, best_r, bux, but, best_sup


@nb.njit(cache=True)
def try_cert(Kv, Av, Bv, m, ux, ut, LI, LJ, P, cellof, deep):
    if not (math.isfinite(ux) and math.isfinite(ut)):
        ux, ut = 0.5, 0.5
    ok, br, bux, but, bsup = try_cert1(Kv, Av, Bv, m, ux, ut, LI, LJ, P, cellof)
    if ok or not deep:
        return ok, br, bux, but, bsup
    if not (math.isfinite(br) and math.isfinite(bux) and math.isfinite(but)):
        br = 1e18
    GX, GT, KK = 32, 16, 4
    topv = np.full(KK, 1e18); topx = np.zeros(KK); topt = np.zeros(KK)
    for gx in range(GX):
        for gt in range(GT):
            sx, st = 2.0 * (gx + 0.5) / GX, (gt + 0.5) / GT
            li, lj = nearest_lift(sx, st)
            x, y = sx - 2 * li - lj, st - lj
            worst = x * x + 3 * y * y
            for i in range(m):
                x0, t0, wx, wt = cellbox(Kv[i], Av[i], Bv[i])
                cx_, ct_ = x0 + wx / 2, t0 + wt / 2
                li, lj = nearest_lift(sx - cx_, st - ct_)
                x, y = sx - cx_ - 2 * li - lj, st - ct_ - lj
                dd = math.sqrt(x * x + 3 * y * y) + 0.5 * math.sqrt(wx * wx + 3 * wt * wt)
                dd = dd * dd
                if dd > worst:
                    worst = dd
                    if worst > topv[KK - 1]:
                        break
            if worst < topv[KK - 1]:
                p = KK - 1
                while p > 0 and topv[p - 1] > worst:
                    topv[p] = topv[p - 1]; topx[p] = topx[p - 1]; topt[p] = topt[p - 1]
                    p -= 1
                topv[p] = worst; topx[p] = sx; topt[p] = st
    for t in range(KK):
        if topv[t] < 1e17:
            ok, r, a, b, sup = try_cert1(Kv, Av, Bv, m, topx[t], topt[t], LI, LJ, P, cellof)
            if ok:
                return 1, r, a, b, sup
            if r < br and math.isfinite(a) and math.isfinite(b):
                br, bux, but, bsup = r, a, b, sup
    return 0, br, bux, but, bsup


@nb.njit(cache=True)
def prune_geom(Kv, Av, Bv, m):
    x0, t0, wx, wt = cellbox(Kv[0], Av[0], Bv[0])
    if 3 * t0 > x0 + wx + 1e-12:
        return True
    dmin2 = rect_min_norm(x0, t0, wx, wt)
    if dmin2 > 1.0:
        return True
    for i in range(1, m):
        xi, ti, wxi, wti = cellbox(Kv[i], Av[i], Bv[i])
        if pair_max2(0.0, 0.0, 0.0, 0.0, xi, ti, wxi, wti) < dmin2 - 1e-9:
            return True
        if pair_max2(x0, t0, wx, wt, xi, ti, wxi, wti) < dmin2 - 1e-9:
            return True
        for j in range(1, i):
            xj, tj, wxj, wtj = cellbox(Kv[j], Av[j], Bv[j])
            if pair_max2(xi, ti, wxi, wti, xj, tj, wxj, wtj) < dmin2 - 1e-9:
                return True
    return False


@nb.njit(cache=True)
def choose_split(Kv, m, sup):
    c = -1; bk = 999
    for i in range(m):
        if Kv[i] < bk:
            bk, c = Kv[i], i
    if sup >= 0 and Kv[sup] == bk:
        c = sup
    return c, bk


@nb.njit(cache=True)
def evaluate(Kv, Av, Bv, m, ux, ut, LI, LJ, P, cellof, stats):
    """returns (status, nx, nt, split cell): status 0 pruned/certified/failed (leaf), 1 split."""
    stats[0] += 1
    if not order_ok(Kv, Av, Bv, m):
        stats[2] += 1; return 0, ux, ut, -1
    if prune_geom(Kv, Av, Bv, m):
        stats[5] += 1; return 0, ux, ut, -1
    ok, r, nx, nt, sup = try_cert(Kv, Av, Bv, m, ux, ut, LI, LJ, P, cellof, False)
    if not ok:
        stats[6] += 1
        ok, r, nx, nt, sup = try_cert(Kv, Av, Bv, m, ux, ut, LI, LJ, P, cellof, True)
    if ok:
        stats[1] += 1; return 0, nx, nt, -1
    c, bk = choose_split(Kv, m, sup)
    if bk >= KMAX:
        stats[3] += 1; return 0, nx, nt, -1
    return 1, nx, nt, c


@nb.njit(cache=True)
def child(Kv, Av, Bv, c, ch, oK, oA, oB):
    oK[:] = Kv; oA[:] = Av; oB[:] = Bv
    if Kv[c] % 2 == 0:
        oA[c] = 2 * Av[c] + ch
    else:
        oB[c] = 2 * Bv[c] + ch
    oK[c] = Kv[c] + 1


@nb.njit(cache=True)
def solve(m, Kv, Av, Bv, ux, ut, stats, maxnodes):
    """stats: [nodes, certified, pruned_order, failed_at_KMAX, maxdepth, pruned_geom, deep_calls]."""
    depth_max = m * KMAX + 2
    stK = np.zeros((depth_max, m), np.int64); stA = np.zeros((depth_max, m), np.int64)
    stB = np.zeros((depth_max, m), np.int64)
    stU = np.zeros((depth_max, 2)); stChild = np.zeros(depth_max, np.int64); stCell = np.zeros(depth_max, np.int64)
    LI = np.zeros(m + 1, np.int64); LJ = np.zeros(m + 1, np.int64)
    P = np.zeros((4 * m + 1, 2)); cellof = np.zeros(4 * m + 1, np.int64)
    d = 0
    stK[0, :] = Kv; stA[0, :] = Av; stB[0, :] = Bv; stU[0, 0], stU[0, 1] = ux, ut
    stChild[0] = -1
    while d >= 0:
        if stats[0] >= maxnodes:
            return
        if stChild[d] == -1:
            if d > stats[4]:
                stats[4] = d
            st, nx, nt, c = evaluate(stK[d], stA[d], stB[d], m, stU[d, 0], stU[d, 1], LI, LJ, P, cellof, stats)
            if st == 0:
                d -= 1; continue
            stCell[d] = c; stChild[d] = 0; stU[d, 0], stU[d, 1] = nx, nt
        if stChild[d] >= 2:
            d -= 1; continue
        ch = stChild[d]; stChild[d] += 1
        child(stK[d], stA[d], stB[d], stCell[d], ch, stK[d + 1], stA[d + 1], stB[d + 1])
        stU[d + 1] = stU[d]; stChild[d + 1] = -1
        d += 1


@nb.njit(cache=True)
def expand(m, FK, FA, FB, FU, nF, oK, oA, oB, oU, stats):
    LI = np.zeros(m + 1, np.int64); LJ = np.zeros(m + 1, np.int64)
    P = np.zeros((4 * m + 1, 2)); cellof = np.zeros(4 * m + 1, np.int64)
    k = 0
    for f in range(nF):
        st, nx, nt, c = evaluate(FK[f], FA[f], FB[f], m, FU[f, 0], FU[f, 1], LI, LJ, P, cellof, stats)
        if st == 0:
            continue
        for ch in range(2):
            child(FK[f], FA[f], FB[f], c, ch, oK[k], oA[k], oB[k])
            oU[k, 0], oU[k, 1] = nx, nt
            k += 1
    return k


@nb.njit(parallel=True, cache=True)
def run_frontier(m, FK, FA, FB, FU, nF, maxnodes_each, S):
    for f in nb.prange(nF):
        st = np.zeros(7, np.int64)
        solve(m, FK[f].copy(), FA[f].copy(), FB[f].copy(), FU[f, 0], FU[f, 1], st, maxnodes_each)
        for q in range(7):
            S[f, q] = st[q]


def run(n, target=200000, maxnodes_each=10**12, parallel=True):
    m = n - 1; t = time.time()
    FK = np.zeros((1, m), np.int64); FA = FK.copy(); FB = FK.copy(); FU = np.array([[0.5, 0.5]])
    stats = np.zeros(7, np.int64)
    if not parallel:
        solve(m, FK[0], FA[0], FB[0], 0.5, 0.5, stats, maxnodes_each)
        FK = FK[:0]
    while 0 < len(FK) < target:
        cap = 2 * len(FK)
        oK = np.zeros((cap, m), np.int64); oA = oK.copy(); oB = oK.copy(); oU = np.zeros((cap, 2))
        k = expand(m, FK, FA, FB, FU, len(FK), oK, oA, oB, oU, stats)
        FK, FA, FB, FU = oK[:k], oA[:k], oB[:k], oU[:k]
    S = np.zeros((max(len(FK), 1), 7), np.int64)
    if len(FK):
        run_frontier(m, FK, FA, FB, FU, len(FK), maxnodes_each, S)
    tot = stats + S.sum(0)
    return dict(v=4, n=n, nodes=int(tot[0]), certified=int(tot[1]), pruned_order=int(tot[2]), pruned_geom=int(tot[5]),
                failed=int(tot[3]), deep_calls=int(tot[6]), frontier=len(FK), secs=round(time.time() - t, 1),
                complete=bool((S[:, 0] < maxnodes_each).all() and stats[0] < maxnodes_each))


if __name__ == '__main__':
    par = sys.argv[1] == 'par'
    for n in map(int, sys.argv[2:]):
        print(json.dumps(run(n, parallel=par)), flush=True)
