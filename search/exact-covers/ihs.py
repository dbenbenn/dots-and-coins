"""Implicit hitting set: smallest Q in the window U with no exact cover by unit disks (squared radius Rn/Rd).
Cuts bad(F) from the GPU; master min |Q| with Q meeting every cut (HiGHS). LB is valid for the window (any family gives
a valid cut, computed exactly); a Q surviving the oracle is only a CANDIDATE until ec proves it."""
import sys, time, json, subprocess, os, numpy as np, highspy
from traces import *; from gpu import Oracle

class Master:
    def __init__(s, n, tl=60, gap=0.0):
        s.n = n; s.h = highspy.Highs(); s.h.setOptionValue('output_flag', False); s.h.setOptionValue('threads', 2)
        s.tl = tl; s.x = [s.h.addVariable(lb=0, ub=1, obj=1) for _ in range(n)]; s.cuts = set(); s.arr = []
    def add(s, B):
        k = 0
        for b in B:
            key = b.tobytes()
            if key in s.cuts: continue
            s.cuts.add(key); ix = np.nonzero(b)[0].astype(np.int32); s.h.addRow(1.0, 1e30, len(ix), ix, np.ones(len(ix))); s.arr.append(b.copy()); k += 1
        return k
    def lp(s):
        s.h.changeColsIntegrality(s.n, np.arange(s.n, dtype=np.int32), np.array([highspy.HighsVarType.kContinuous]*s.n)); s.h.run()
        return s.h.getInfo().objective_function_value, np.array(s.h.getSolution().col_value)
    def mip(s, tl=None, start=None):
        s.h.changeColsIntegrality(s.n, np.arange(s.n, dtype=np.int32), np.array([highspy.HighsVarType.kInteger]*s.n))
        s.h.setOptionValue('time_limit', s.h.getRunTime() + (tl or s.tl)); s.h.run(); i = s.h.getInfo()
        return i.mip_dual_bound, np.array(s.h.getSolution().col_value) > .5, i.objective_function_value

def minimal(B, cap=1500):
    """inclusion-minimal members among the (at most cap) smallest distinct sets"""
    P = np.packbits(B, axis=1); P = np.pad(P, ((0, 0), (0, -P.shape[1] % 8))).copy().view(np.uint64)
    _, ix = np.unique(P, axis=0, return_index=True); ix = ix[np.argsort(B[ix].sum(1), kind='stable')][:cap]; P = P[ix]; keep = []; alive = np.ones(len(ix), bool)
    for i in range(len(ix)):
        if not alive[i]: continue
        keep.append(ix[i]); alive[i+1:] &= ((P[i] & ~P[i+1:]) != 0).any(1)
    return list(B[keep])

def greedy(cuts, n, rng, w=None):
    """randomised greedy hitting set + redundancy removal"""
    C = cuts; un = np.ones(len(C), bool); q = np.zeros(n, bool)
    while un.any():
        g = C[un].sum(0)*(1 + .15*rng.random(n))
        if w is not None: g = g*(.3 + w)
        p = int(np.argmax(g)); q[p] = True; un &= ~C[:, p]
    cnt = C[:, q].sum(1)
    for p in rng.permutation(np.nonzero(q)[0]):
        if (cnt[C[:, p]] >= 2).all(): q[p] = False; cnt -= C[:, p]
    return q

def region(form, R, W, H, ox=0., oy=0.):
    """lattice points in a W x H rectangle (unit-disk units) centered at the lattice offset (ox,oy)"""
    a, b, c = form; L = np.linalg.cholesky(np.array([[a, b], [b, c]], float)).T/R**.5; m = int(3*R**.5) + 4
    P = np.array([(x, y) for x in range(-m, m) for y in range(-m, m)]); XY = (P - np.array([ox, oy])) @ L.T
    k = (abs(XY[:, 0]) <= W/2 + 1e-9) & (abs(XY[:, 1]) <= H/2 + 1e-9); return [tuple(map(int, p)) for p in P[k]]

def solve(U, form, Rn, Rd, maxsec=600, K=16, log=print, NQ=8, steps=800, target=138):
    """status: 'coverable' (whole window has an exact cover), 'pruned' (LB >= target), 'candidate' (Q < target survives
    the long oracle run), 'time'."""
    t0 = time.time(); el = lambda: '%.0fs' % (time.time()-t0); n = len(U); T = sorted(traces(U, form, Rn, Rd)); t1 = time.time()
    O = Oracle(words(T, n), n, K=K, NQ=NQ); M = Master(n); rng = np.random.default_rng(0)
    log(f'n {n} traces {len(T)} ({t1-t0:.0f}s) setup {el()}'); W4 = 4*O.W
    pk = lambda q: np.pad(np.packbits(q, axis=-1, bitorder='little'), [(0, 0)]*(q.ndim-1) + [(0, W4 - (n+7)//8)]).view(np.uint32)
    def fam(Qs, st, beta):
        """bad sets that miss their Q"""
        o = O.run(pk(Qs), st, 1., beta, 1., .15); z = o[:, 0] == 0; which = np.arange(len(o)) % NQ; B = O.bad(o[z][:, 2:])
        assert not (B & Qs[which[z]]).any(); return B
    res = lambda st, **k: dict(status=st, n=n, T=len(T), lb=lb, best=best, cuts=len(M.arr), secs=round(time.time()-t0), **k)
    lb = 0.; best = None; B = fam(np.ones((NQ, n), bool), 3000, 0.)
    if len(B): return res('coverable')
    for b in (.3, 1.):
        o = O.run(pk(np.zeros((NQ, n), bool)), 3000, 1., b, 1., .15); B = O.bad(o[:, 2:]); M.add(minimal(B[B.any(1)])[:300])
    it = 0; phase = 'lp'; stall = 0
    while time.time() - t0 < maxsec:
        it += 1
        if it % 4 == 1 or phase == 'mip': lpv, x = M.lp(); lb = max(lb, lpv)
        CA = np.array(M.arr); Qs = np.array([greedy(CA, n, rng, x if j % 2 else None) for j in range(NQ)])
        if phase == 'mip':
            d, q, ub = M.mip(40); lb = max(lb, d)
            if q.any() and all((c & q).any() for c in M.arr): Qs[0] = q
        if np.ceil(lb - 1e-6) >= target: log(it, 'pruned LB %.2f' % lb, 'cuts', len(M.arr), el()); return res('pruned')
        B = fam(Qs, steps, .1); hit = np.array([(~(B & q).any(1)).any() if len(B) else False for q in Qs]); survivors = []
        for j in np.nonzero(~hit)[0]:
            if int(Qs[j].sum()) >= min(best or 10**9, 10**9) and j: continue
            B2 = fam(np.repeat(Qs[j:j+1], NQ, 0), 6000, .1)
            if len(B2): B = np.concatenate([B, B2]) if len(B) else B2
            else:
                sz = int(Qs[j].sum()); survivors.append(sz)
                if best is None or sz < best:
                    best = sz; bestq = np.nonzero(Qs[j])[0].tolist(); log('  survivor', sz, 'it', it, el())
        new = M.add(minimal(B[rng.permutation(len(B))[:2500]])[:250]) if len(B) else 0
        if it % 40 == 1: log(it, phase, 'LP %.2f LB %.2f' % (lpv, lb), 'greedy', int(Qs.sum(1).min()), 'cuts', len(M.arr), 'new', new, 'best', best, el())
        stall = stall + 1 if new < 10 else 0
        if phase == 'lp' and stall >= 4: phase = 'mip'; stall = 0
        if best is not None and np.ceil(lb - 1e-6) >= best: break
    return res('candidate' if best is not None and best < target else 'time' if best is None or np.ceil(lb-1e-6) < best else 'done', q=[U[i] for i in bestq] if best else None)

if __name__ == '__main__':
    for spec in sys.argv[1].split(';'):                     # name,R*8,W,H,sec
        nm, R8, W, H, sec = spec.split(','); form = {'sq': (1, 0, 1), 'tri': (2, 1, 2)}[nm]; U = region(form, int(R8)/8, float(W), float(H))
        print('==', spec, flush=True); r = solve(U, form, int(R8), 8, float(sec)); r['spec'] = spec
        print(json.dumps({k: v for k, v in r.items() if k != 'q'}), flush=True); open('ihs.jsonl', 'a').write(json.dumps(r) + '\n')
