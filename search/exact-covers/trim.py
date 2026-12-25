"""Iterated trimming: from a (GPU-)non-coverable window delete points while the oracle finds no exact cover.
Results are candidates; verify.py proves them."""
import sys, time, json, numpy as np
from traces import *; from gpu import Oracle
from ihs import region, minimal
class Coverable(Exception): pass          # a family covering the whole window exactly once was found
class Trim:
    def __init__(s, U, form, Rn, Rd, K=16, NQ=8, seed=0, log=print):
        s.U, s.n, s.NQ, s.log = U, len(U), NQ, log; s.rng = np.random.default_rng(seed); t = time.time()
        T = sorted(traces(U, form, Rn, Rd)); s.T = len(T); s.O = Oracle(words(T, s.n), s.n, K=K, NQ=NQ); s.C = np.zeros((0, s.n), np.uint8); s.calls = 0; s.steps = 1500; s.missed = 0; s.deadline = 1e18
        log(f'n {s.n} traces {s.T} setup {time.time()-t:.0f}s')
    def ask(s, Qs, steps):
        """for each Q: True if a cover was found; stores the cuts"""
        o = s.O; p = np.packbits(Qs, axis=1, bitorder='little'); p = np.pad(p, ((0, 0), (0, 4*o.W - p.shape[1]))).view(np.uint32)
        r = o.run(p, steps, 1., .1, 1., .15); s.calls += 1; z = r[:, 0] == 0; which = np.arange(len(r)) % s.NQ; found = np.zeros(s.NQ, bool); found[which[z]] = True
        if z.any():
            B = o.bad(r[z][:, 2:]); assert not (B & Qs[which[z]]).any()
            keep = []
            for j in np.nonzero(found)[0]: keep += minimal(B[which[z] == j], 60)[:12]
            s.C = np.vstack([s.C, np.unique(np.array(keep, np.uint8), axis=0)])
            if len(s.C) > 60000: s.C = s.C[np.sort(np.argsort(s.C.sum(1), kind='stable')[:40000])]
        return found
    def locked(s, Q):
        h = s.C[:, Q].sum(1) if len(s.C) else np.zeros(0)
        L = np.zeros(s.n, bool); one = s.C[h == 1]
        if len(one): L = (one.any(0)) & Q
        return L
    def miss(s):
        s.missed += 1
        if s.missed % 12 == 0: s.steps = min(12000, int(s.steps*1.5))
    def verify(s, Q, steps=8000, rounds=2):
        for _ in range(rounds):
            if s.ask(np.repeat(Q[None], s.NQ, 0), steps).any(): return False
        return True
    def repair(s, Q):
        """add points until every known cut is hit"""
        Q = Q.copy()
        while True:
            m = s.C[s.C[:, Q].sum(1) == 0]
            if not len(m): return Q
            if (m.sum(1) == 0).any(): raise Coverable
            Q[int(np.argmax(m.sum(0)*(1 + .3*s.rng.random(s.n))))] = True
    def trim(s, Q, pref=None, steps=None, orb=None):
        """delete groups (orbits) while no cover is found; pref: small = delete first"""
        Q = Q.copy(); size = 8
        while True:
            if len(s.C) and (s.C[:, Q].sum(1) == 0).any(): Q = s.repair(Q); s.miss()
            if time.time() > s.deadline: return None
            free = np.nonzero(Q & ~s.locked(Q))[0]
            if not len(free): break
            pr = s.rng.random(len(free)) + (0 if pref is None else 2*pref[free]); free = free[np.argsort(pr)]
            size = max(1, min(size, len(free)))
            Qs = np.repeat(Q[None], s.NQ, 0)
            for j in range(s.NQ):
                if size == 1: d = free[j % len(free):][:1]
                else: d = free[:4*size][s.rng.permutation(min(4*size, len(free)))[:size]]
                Qs[j, d] = False
            # a group may already violate known cuts
            f = s.ask(Qs, steps or s.steps); f |= np.array([(s.C[:, q].sum(1) == 0).any() for q in Qs]) if len(s.C) else False
            ok = np.nonzero(~f)[0]
            if len(ok): Q = Qs[ok[0]]; size = size if len(ok) < s.NQ//2 else size*2
            else: size = max(1, size//2)
        return Q
def improve(s, full, sec, on_best, log=print, init=None):
    """iterated trimming for sec seconds; returns the best size"""
    t0 = time.time(); s.deadline = t0 + sec; cur = init; best = None if init is None else int(init.sum()); it = 0; hist = []
    while time.time() < s.deadline:
        it += 1
        if cur is None: Q0 = full
        else:
            Q0 = cur.copy(); Q0[s.rng.choice(np.nonzero(Q0)[0], int(s.rng.integers(3, 14)), replace=False)] = False
            fr = np.nonzero(full)[0]; Q0[s.rng.choice(fr, min(len(fr), int(s.rng.integers(5, 40))), replace=False)] = True; Q0 = s.repair(Q0)
            while time.time() < s.deadline and not s.verify(Q0, s.steps, 1): Q0 = s.repair(Q0)
        Q = s.trim(Q0, None if cur is None else cur.astype(float)*s.rng.choice([0, .3, 1]))
        while Q is not None and not s.verify(Q): s.miss(); Q = s.trim(s.repair(Q))
        if Q is None: break
        sz = int(Q.sum()); hist.append(sz)
        if cur is None or sz <= cur.sum(): cur = Q
        if best is None or sz < best: best = sz; log('    it', it, 'size', sz, 'calls', s.calls, 'missed', s.missed, 'steps', s.steps, '%.0fs' % (time.time()-t0)); on_best(Q, sz)
    log('    end best', best, 'iterations', it, 'missed', s.missed, 'steps', s.steps, 'last', hist[-6:]); return best
