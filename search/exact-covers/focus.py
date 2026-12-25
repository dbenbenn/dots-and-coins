"""long trimming runs on one (lattice, r^2): several windows, restarts and continuation from the best sets. usage: focus.py lat p q sec_per_run hours w,h ..."""
import sys, glob
from sweep import *; import sweep
nm, p, q, tsec, hours = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4]), float(sys.argv[5]); W = [tuple(map(int, x.split(','))) for x in sys.argv[6:]]
best = min([json.loads(l)['n'] for l in open('proofs.jsonl') if 'NON' in l] + [138]); t0 = time.time(); k = 0; pool = {}
for f in glob.glob(f'cand/{nm}_{p}_{q}_*.json'): r = json.load(open(f)); pool.setdefault((r['w'], r['h']), []).append(r['Q'])
while time.time() - t0 < hours*3600:
    w, h = W[k % len(W)]; s = inst(nm, p, q, w, h, seed=int(time.time()) % 10**6); ix = {tuple(u): i for i, u in enumerate(s.U)}; init = None
    # odd rounds continue from a known good set (any window whose points fit), even rounds start afresh
    if (k // len(W)) % 2 == 1:
        c = [Q for L in pool.values() for Q in L if all(tuple(x) in ix for x in Q)]
        if c:
            m = min(map(len, c)); c = [Q for Q in c if len(Q) <= m + 1]; Q = c[s.rng.integers(len(c))]; init = np.zeros(s.n, bool); init[[ix[tuple(x)] for x in Q]] = True
    log(f'RUN {k+1}: {nm} {p}/{q} {w} x {h}', 'from', None if init is None else int(init.sum())); k += 1
    def got(Q, sz):
        global best
        if sz > best + 1: return
        if not s.verify(Q, 30000, 4): log('  ', sz, 'refuted by a longer GPU run'); return
        rec = dict(lat=nm, p=p, q=q, w=w, h=h, size=sz, form=FORM[nm], Rn=(2 if nm == 'tri' else 1)*p, Rd=q, Q=[s.U[i] for i in np.nonzero(Q)[0]]); pool.setdefault((w, h), []).append(rec['Q'])
        if sz < best: best = sz; log('  *** candidate', sz); prove(rec)
    try: improve(s, np.ones(s.n, bool), tsec, got, log, init)
    except Coverable: log('  window is coverable after all')
    log('  BEST', best)
