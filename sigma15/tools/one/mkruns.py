"""Predicted values of the cells of S from a sample (S.csv of sample.py), so that Lean computes every cell once only.
mkruns.py test N THREADS : N random unsampled cells of the blocks called smooth, computed and compared with the prediction
mkruns.py stat           : how many cells are smooth, how many have to be computed before (dense blocks)
A block = the cells between two neighbors of the sample. Smooth: the sample cells around it are predicted by their neighbors (cubic, distance 2 blocks) up to TOL; ends of segments: dense.
Values of a run: at the node between two cells the larger of both predicted lines, plus MARGIN. Unit: that of S1."""
import csv, sys, subprocess, random, bisect, concurrent.futures as cf
import numpy as np
from sched import SEG
TOL, MARGIN = .01, .01
def load(fn='S.csv'):
    D = {}
    for x in csv.reader(open(fn)): D[(int(x[0]), int(x[1]))] = (float(x[2]), float(x[3]))
    return D
def lag(xs, ys, x):
    s = 0.
    for i, xi in enumerate(xs):
        p = ys[i]
        for j, xj in enumerate(xs):
            if j != i: p *= (x - xj) / (xi - xj)
        s += p
    return s
class Seg:
    def __init__(self, k, D):
        self.k = k; self.env, self.a, self.b, self.e, self.tol, self.n = SEG[k]
        self.I = [i for i in range(self.n) if (self.b + 2 * self.a * i + self.a, self.a) in D]
        self.V = [D[(self.b + 2 * self.a * i + self.a, self.a)] for i in self.I]
        I, V = self.I, self.V; m = len(I); self.err = [9.] * m
        for t in range(2, m - 2):       # leave one out
            q = [t - 2, t - 1, t + 1, t + 2]
            self.err[t] = max(abs(lag([I[j] for j in q], [V[j][c] for j in q], I[t]) - V[t][c]) for c in (0, 1))
        # block t: cells from I[t] to I[t+1]
        self.smooth = [t >= 1 and t + 2 < m and max(self.err[max(0, t - 1):t + 3]) < TOL for t in range(m - 1)]
    def cell(self, i):
        """prediction (value, change to the right end), smooth?"""
        t = min(max(bisect.bisect_right(self.I, i) - 1, 0), len(self.I) - 1)
        if self.I[t] == i: return self.V[t], True
        if not self.smooth[t]: return None, False
        q = [t - 1, t, t + 1, t + 2]
        return tuple(lag([self.I[j] for j in q], [self.V[j][c] for j in q], i) for c in (0, 1)), True
    def nsmooth(self): return sum(self.I[t + 1] - self.I[t] for t in range(len(self.I) - 1) if self.smooth[t])
def bench(env, a, tol, rcs):
    r = subprocess.run(['build/bench'] + [str(env[i]) for i in (1, 2, 3, 4)] + ['cells', f'{a}:' + ':'.join(map(str, tol)) + ':' + ','.join(map(str, rcs))], capture_output=True, text=True, env={'LEAN_NUM_THREADS': '1'})
    return [(int(l.split()[1]), float(l.split()[2]), float(l.split()[3]), float(l.split()[4])) for l in r.stdout.split('\n') if l.startswith('cell')]
if __name__ == '__main__':
    D = load(); S = [Seg(k, D) for k in range(4, len(SEG))]
    if sys.argv[1] == 'stat':
        for s in S: print(s.k, 'r', round(s.b / 2**25, 4), round(s.e / 2**25, 4), 'cells', s.n, 'smooth', s.nsmooth(), f'{100 * s.nsmooth() / s.n:.0f} %')
        print('all', sum(s.n for s in S), 'smooth', sum(s.nsmooth() for s in S))
    else:
        N, TH = int(sys.argv[2]), int(sys.argv[3]); random.seed(int(sys.argv[4]) if len(sys.argv) > 4 else 1); jobs = {}
        for s in S:
            c = [i for t in range(len(s.I) - 1) if s.smooth[t] for i in range(s.I[t] + 1, s.I[t + 1])]
            for i in random.sample(c, min(len(c), max(2, N * s.n // 180000))): jobs.setdefault((s.env, s.a, s.tol, len(jobs.get((s.env, s.a, s.tol, 0), [])) * 0), []).append((s, i))
        L = []
        for (env, a, tol, _), v in jobs.items():
            for j in range(0, len(v), 12): L.append((env, a, tol, v[j:j + 12]))
        def run(j):
            env, a, tol, v = j; R = {x[0]: x for x in bench(env, a, tol, [s.b + 2 * a * i + a for s, i in v])}
            return [(s.k, i, R[s.b + 2 * a * i + a][1:], s.cell(i)[0]) for s, i in v]
        with cf.ThreadPoolExecutor(TH) as ex: out = sum(ex.map(run, L), [])
        d = np.array([max(x[2][0] + x[2][1] - x[3][0] - x[3][1], x[2][0] - x[2][1] - x[3][0] + x[3][1]) for x in out])
        print(len(d), 'cells; true end value minus prediction: max', d.max().round(5), '99 %', np.quantile(d, .99).round(5), 'median', np.median(d).round(5), '; above MARGIN', int((d > MARGIN).sum()), '; mean ms', np.mean([x[2][2] for x in out]).round())
        for j in np.argsort(-d)[:6]: print(out[j][0], out[j][1], d[j].round(5), out[j][2], [round(float(z), 5) for z in out[j][3]])
