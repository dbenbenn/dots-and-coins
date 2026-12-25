"""Smallest mirror-symmetric non-coverable subset of a window, exactly up to the oracle: min-weight hitting set over the
orbits (HiGHS, 2 threads) against cuts found by the GPU. LB is valid for symmetric sets (every cut is a real cover)."""
import highspy
from sig import *
def solve(XY, sec, target=43, log=print, seed=0, sym=True, on_best=None, group='D2'):
    s = SymTrim(XY, sym=sym, group=group, K=7, seed=seed)
    if not s.ok: return dict(status='no symmetry')
    m = len(s.orb); w = np.array([len(o) for o in s.orb], float); t0 = time.time(); s.deadline = t0 + sec
    full = np.ones(s.n, bool)
    if not s.verify(full, 3000, 2): return dict(status='coverable')
    h = highspy.Highs(); h.setOptionValue('output_flag', False); h.setOptionValue('threads', 2); [h.addVariable(lb=0, ub=1, obj=0.) for v in w]
    h.changeColsIntegrality(m, np.arange(m, dtype=np.int32), np.array([highspy.HighsVarType.kInteger]*m)); have = set(); A = []; best = None; lb = 0.; it = 0; last = 0; O = np.zeros((m, s.n), np.uint8)
    for j, o in enumerate(s.orb): O[j, o] = 1
    pts = lambda x: (x.astype(np.uint8) @ O) > 0
    def absorb():
        nonlocal A
        c = (s.C.astype(np.float32) @ O.T.astype(np.float32) > 0); c = c[np.argsort(c.sum(1), kind='stable')]; new = 0
        for r in c:
            k = r.tobytes()
            if k in have: continue
            have.add(k)
            if A and (np.array(A) <= r).all(1).any(): continue
            ix = np.nonzero(r)[0].astype(np.int32); h.addRow(1., 1e30, len(ix), ix, np.ones(len(ix))); A.append(r); new += 1
        s.C = np.zeros((0, s.n), np.uint8); return new
    def ask(Qs, st):
        if len(Qs) < s.NQ: Qs = np.array([Qs[i % len(Qs)] for i in range(s.NQ)])
        return s.ask(Qs, st)
    r0 = s.rng
    for _ in range(12):                                         # starting cuts: random sparse symmetric sets
        ask(np.array([pts(r0.random(m) < r0.uniform(.15, .6)) for _ in range(s.NQ)]), 300)
    absorb()
    # phase 1: greedy hitting sets of at most target-1 points against the cuts, as long as greedy finds them (no MIP);
    # phase 2: HiGHS decides whether one exists at all (feasibility: weight <= target-1); infeasible = design ruled out.
    h.addRow(-1e30, float(target - 1), m, np.arange(m, dtype=np.int32), w.astype(float)); dead = 0; nmip = 0; gmin = 0; a = None
    def greedy(k):
        """k randomised greedy hitting sets with redundancy removal and a drop-and-repair improvement"""
        out = []; F = a.astype(np.float32)
        for _ in range(k):
            y = np.zeros(m, bool); by = None
            for rep in range(6):
                cnt = F[:, y].sum(1) if y.any() else np.zeros(len(F), np.float32); un = cnt == 0; noise = 1 + r0.uniform(.05, .5)*r0.random(m)
                while un.any(): p = int(np.argmax(F[un].sum(0)/w*noise)); y[p] = True; un &= ~a[:, p]
                cnt = F[:, y].sum(1)
                for p in sorted(np.nonzero(y)[0], key=lambda p: -w[p]*r0.random()):
                    if (cnt[a[:, p]] >= 2).all(): y[p] = False; cnt = cnt - F[:, p]
                if by is None or w[y].sum() < w[by].sum(): by = y.copy()
                y = by.copy(); z = np.nonzero(y)[0]; y[r0.choice(z, max(1, len(z)//4), replace=False)] = False
            out.append(by)
        return out
    a = np.array(A)
    while time.time() - t0 < sec:
        it += 1; ys = greedy(s.NQ); small = [y for y in ys if w[y].sum() <= target - 1]; gmin = min(w[y].sum() for y in ys)
        if time.time() - last > 120: last = time.time(); log('    it', it, 'greedy %d' % gmin, 'MIPs', nmip, 'cuts', len(A), '%.0fs' % (time.time()-t0))
        dead = 0 if small else dead + 1
        if dead >= 4:
            nmip += 1; h.setOptionValue('time_limit', h.getRunTime() + max(5., sec - (time.time() - t0))); h.run(); st = h.getModelStatus()
            if st == highspy.HighsModelStatus.kInfeasible: return dict(status='pruned', lb=float(target), best=best, cuts=len(A), orbits=m, mips=nmip, secs=round(time.time()-t0))
            if st not in (highspy.HighsModelStatus.kOptimal,): break
            small = [np.array(h.getSolution().col_value) > .5]; dead = 2
        elif not small: small = ys
        Q = np.array([pts(y) for y in small]); f = ask(Q, 300)[:len(Q)]
        for j in np.nonzero(~f)[0]:
            if Q[j].sum() <= target - 1 and not ask(Q[j:j+1], 3000).any() and not ask(Q[j:j+1], 10000).any():
                sz = int(Q[j].sum()); log('    survivor', sz, '%.0fs' % (time.time()-t0)); on_best and on_best(Q[j], sz)
                if best is None or sz < best: best = sz
                return dict(status='FOUND', lb=0., best=best, cuts=len(A), orbits=m, mips=nmip, secs=round(time.time()-t0))
        absorb(); a = np.array(A)
    return dict(status='time', lb=float(gmin), best=best, cuts=len(A), orbits=m, mips=nmip, secs=round(time.time()-t0))
if __name__ == '__main__':
    from ssweep import L, design
    d = L[int(sys.argv[1])]; print(d, solve(design(d), float(sys.argv[2]), target=int(sys.argv[3]), group=d[-1]))
