"""refine.py list [S.csv]: the middle cell of every block of the sample that is not predicted well (mkruns.py), as lines "program settings (4), half width, tolerances (3), center"
refine.py all [S.csv] : every cell that is still guessed (runs.py)
refine.py run LIST THREADS S.csv : computes these cells and appends them to S.csv (restartable; order: random)"""
import sys, subprocess, threading, random, concurrent.futures as cf
if sys.argv[1] == 'list':
    from runs import M, SEGS
    D = M.load(*sys.argv[2:3]); out = []
    for k, (env, a, b, e, tol, n) in enumerate(SEGS):
        s = M.Seg(k, D)
        for t in range(len(s.I) - 1):
            if not s.smooth[t] and s.I[t + 1] - s.I[t] > 1: out.append((*env[1:5], a, *tol, b + 2 * a * ((s.I[t] + s.I[t + 1]) // 2) + a))
    print('\n'.join(' '.join(map(str, x)) for x in out))
elif sys.argv[1] == 'all':
    from runs import M, SEGS, all_runs
    for r in all_runs(fn=(sys.argv[2:] or [None])[0], mask=True):
        env, a, b, e, tol, n = SEGS[r[3]]
        for i in r[5]: print(*env[1:5], a, *tol, r[1] + 2 * a * i + a)
else:
    L = [tuple(map(int, l.split())) for l in open(sys.argv[2])]; TH, OUT = int(sys.argv[3]), sys.argv[4]; done = {tuple(map(int, l.split(',')[:2])) for l in open(OUT)}; J = {}
    for x in L:
        if (x[8], x[4]) not in done: J.setdefault((x[:4], x[4], x[5:8]), []).append(x[8])
    jobs = [(*g, v[i:i + 100]) for g, v in J.items() for i in range(0, len(v), 100)]; random.seed(1); random.shuffle(jobs); lk = threading.Lock(); f = open(OUT, 'a'); c = [0]
    print(sum(len(j[3]) for j in jobs), 'cells in', len(jobs), 'jobs', flush=True)
    def run(j):
        env, a, tol, v = j; r = subprocess.run(['build/bench'] + list(map(str, env)) + ['cells', f'{a}:' + ':'.join(map(str, tol)) + ':' + ','.join(map(str, v))], capture_output=True, text=True, env={'LEAN_NUM_THREADS': '1'})
        with lk:
            for l in r.stdout.split('\n'):
                if l.startswith('cell'): _, rc, x, s, ms = l.split(); f.write(f'{rc},{a},{x},{s}\n')
            f.flush(); c[0] += 1; print(c[0], 'of', len(jobs), 'exit', r.returncode, flush=True)
    with cf.ThreadPoolExecutor(TH) as ex: list(ex.map(run, jobs))
