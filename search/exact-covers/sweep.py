"""Sweep: (lattice, r^2) -> smallest GPU-non-coverable w x h windows -> trim -> exact check of anything < TARGET."""
import sys, os, time, json, subprocess, numpy as np
from trim import *
TARGET = 138; FORM = {'sq': (1, 0, 1), 'tri': (2, 1, 2)}; CELL = {'sq': 1., 'tri': 3**.5/2}; ROW = {'sq': 1., 'tri': 3**.5/2}
LIST = [('sq',85,2),('tri',91,3),('sq',65,2),('tri',37,1),('sq',145,4),('tri',133,3),('sq',50,1),('tri',147,4),('sq',45,1),('tri',49,1),('sq',185,4),('tri',98,3),('sq',40,1),
        ('tri',43,1),('sq',169,4),('tri',39,1),('sq',37,1),('tri',31,1),('sq',34,1),('tri',169,4),('sq',73,2),('tri',28,1),('sq',221,4),('tri',36,1),('sq',41,1),('tri',121,3),('sq',89,2),('sq',52,1),('tri',52,1)]
def win(nm, w, h): return [(x - (j//2 if nm == 'tri' else 0), j) for j in range(h) for x in range(w)]
def log(*a): print(time.strftime('%d %H:%M'), *a, flush=True)
def inst(nm, p, q, w, h, **k):
    U = win(nm, w, h); mul = 2 if nm == 'tri' else 1; return Trim(U, FORM[nm], mul*p, q, log=lambda *a: None, **k)
def noncov(nm, p, q, w, h): s = inst(nm, p, q, w, h); return s.verify(np.ones(s.n, bool), 4000, 2)
procs = []
def prove(rec):
    f = f"cand/{rec['lat']}_{rec['p']}_{rec['q']}_{rec['size']}_{int(time.time())}.json"; json.dump(rec, open(f, 'w')); procs.append(subprocess.Popen(['nice', '-n', '15', 'python3', 'prove.py', f]))
def one(nm, p, q, tsec):
    r = (p/q)**.5; found = []; small = 10**9
    for h in range(int(.9*r/ROW[nm]) + 1, int(2.3*r/ROW[nm]) + 1):
        lo, hi = max(int(.9*r), int(h*ROW[nm]) - 1), 330//h           # noncoverable for w in (lo, hi]?
        if hi <= lo or not noncov(nm, p, q, hi, h): continue
        while hi - lo > 1:
            m = (lo + hi)//2
            if noncov(nm, p, q, m, h): hi = m
            else: lo = m
        found.append((hi*h, hi, h)); log('  minimal window', hi, 'x', h, '=', hi*h, 'phys %.2f x %.2f' % ((hi-1)/r, (h-1)*ROW[nm]/r))
    found.sort(); out = []
    if not found: log('  no non-coverable window with <= 330 points'); return None
    todo = found[:3]; n0, w0, h0 = found[0]
    if (w0+2)*(h0+1) <= 340: todo.append(((w0+2)*(h0+1), w0+2, h0+1))
    for n, w, h in todo:
        log('  trim', w, 'x', h, n); s = inst(nm, p, q, w, h, seed=int(time.time()) % 10**6)
        def got(Q, sz):
            rec = dict(lat=nm, p=p, q=q, w=w, h=h, size=sz, form=FORM[nm], Rn=(2 if nm == 'tri' else 1)*p, Rd=q, Q=[s.U[i] for i in np.nonzero(Q)[0]]); open('sweep_sets.jsonl', 'a').write(json.dumps(rec) + '\n')
            if sz < TARGET:
                if not s.verify(Q, 30000, 4): log('  candidate', sz, 'refuted by a longer GPU run'); return
                log('  *** candidate', sz); prove(rec)
        try: out.append(improve(s, np.ones(s.n, bool), tsec, got, log))
        except Coverable: log('    window is coverable after all')
    return min([x for x in out if x] or [None])
if __name__ == '__main__':
    os.makedirs('cand', exist_ok=True); tsec = float(sys.argv[1]); done = {tuple(json.loads(l)['key']) for l in open('sweep_done.jsonl')} if os.path.exists('sweep_done.jsonl') else set()
    for i, (nm, p, q) in enumerate(LIST):
        if (nm, p, q) in done: continue
        log(f'DESIGN {i+1} of {len(LIST)}: {nm} r^2 = {p}/{q}, {p/q/CELL[nm]:.1f} points per unit area'); t = time.time(); b = one(nm, p, q, tsec)
        log('  BEST', b, '%.0f min' % ((time.time()-t)/60)); open('sweep_done.jsonl', 'a').write(json.dumps(dict(key=(nm, p, q), best=b)) + '\n')
    for x in procs: x.wait()
