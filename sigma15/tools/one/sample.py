"""sample.py STEP THREADS OUT.csv : the bound of S on every STEP-th cell of the schedule (sched.py), restartable. Lines: center, half width (2^-25), value at the center, change to the right end (unit of S1).
Values are upper bounds on their own cells only; between them the caller interpolates (for training, not for the proof). First cell: (0, 10000] as one."""
import sys, os, subprocess, concurrent.futures as cf, threading
from sched import SEG
STEP, TH, OUT = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
done = {int(l.split(',')[0]) for l in open(OUT)} if os.path.exists(OUT) else set(); jobs = []
S = [((7, 6, 5, 7, 9), 5000, 0, 10000, (200, 1000, 200), 1)]
for env, a, b, e, tol, n in SEG[1:]:
    if e <= 10000: continue
    if b < 10000: b = 10000; n = -(-(e - b) // (2 * a))
    S.append((env, a, b, e, tol, n))
for env, a, b, e, tol, n in S:
    st = 1 if n == 1 else max(1, min(STEP, n // 40)); q = sorted(set(range(0, n, st)) | {n - 1} | ({1, 2, 4} if n > 8 else set()))          # both ends of every segment
    c = [r for r in (b + 2 * a * i + a for i in q) if r not in done]
    for i in range(0, len(c), 300): jobs.append((env, a, tol, c[i:i + 300]))
print(sum(len(j[3]) for j in jobs), 'cells to do in', len(jobs), 'jobs', flush=True); lk = threading.Lock(); f = open(OUT, 'a'); k = [0]
def run(j):
    env, a, tol, c = j
    r = subprocess.run(['build/bench'] + [str(env[i]) for i in (1, 2, 3, 4)] + ['cells', f'{a}:' + ':'.join(map(str, tol)) + ':' + ','.join(map(str, c))], capture_output=True, text=True, env={'LEAN_NUM_THREADS': '1'})
    with lk:
        for l in r.stdout.split('\n'):
            if l.startswith('cell'): _, rc, v, s, ms = l.split(); f.write(f'{rc},{a},{v},{s}\n')
        f.flush(); k[0] += 1; print(k[0], 'of', len(jobs), r.returncode, flush=True)
import random; random.seed(1); random.shuffle(jobs)
with cf.ThreadPoolExecutor(TH) as ex: list(ex.map(run, jobs))
