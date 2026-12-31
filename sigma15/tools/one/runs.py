"""runs.py [NCELL] : all runs of S from the sample S.csv, for the certificate: list of (a, b, values at the nodes in 2^-25, segment, number of guessed cells).
A node takes the larger of the lines of its two cells plus MARGIN (S.csv is in units of S, that is kappa S / 6.5 ... see mkruns.py). Cells that are neither sampled nor smooth are GUESSED (linear interpolation of the sample plus GUESS);
Lean refuses a run whose values are too low, so a guess is never believed, but it may have to be replaced by a dense pass."""
import sys, os, numpy as np
sys.path[:0] = [os.path.dirname(os.path.abspath(__file__))]
import mkruns as M
GUESS = .05
# schedule of the runs, as in sample.py: (0, 10000] is one cell (its bound lies below S(.001), and S is constant up to .001 in the certificate)
SEGS = [((7, 6, 5, 7, 9), 5000, 0, 10000, (200, 1000, 200), 1)]
for env, a, b, e, tol, n in M.SEG[1:]:
    if e <= 10000: continue
    if b < 10000: b = 10000; n = -(-(e - b) // (2 * a)); e = b + 2 * a * n
    if b < 1879048193: SEGS.append((env, a, b, e, tol, n))
M.SEG = SEGS
# cells whose values from the sample were too low when Lean ran them: half width, center -> least values at the two ends in 2^-25 (diag: store/sfix.py)
FIX = {tuple(map(int, l.split()[:2])): tuple(map(int, l.split()[2:4])) for l in open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'fix.txt'))}
KS = 17320.508075688772
def all_runs(ncell=2048, fn=None, mask=False, fix=True):          # fix=False: as in the runs of 29 December (StoreRuns.runs, SRun*); the certificate takes the corrected ones (StoreRuns1.runs1)
    D = M.load(fn or os.path.join(os.path.dirname(os.path.abspath(__file__)), 'S.csv')); out = []
    xs = np.array(sorted(k[0] for k in D), float); w = {k[0]: k[1] for k in D}; ys = np.array([D[(int(x), w[int(x)])][0] for x in xs])
    for k, (env, a, b, e, tol, n) in enumerate(M.SEG):
        s = M.Seg(k, D); v = np.full(n + 1, -1e9); g = np.zeros(n, bool)
        for i in range(n):
            p = s.cell(i)[0] if s.I else None
            if p is None and s.I and s.n == len(s.I): p = s.V[i]
            if p is None: r = b + 2 * a * i + a; p = (np.interp(r, xs, ys) + GUESS, 0.); g[i] = True
            v[i] = max(v[i], p[0] - p[1]); v[i + 1] = max(v[i + 1], p[0] + p[1])
        for o in range(0, n, ncell):
            c = min(ncell, n - o)
            if b + 2 * a * o >= 1879048193: continue          # begins beyond 56
            out.append((a, b + 2 * a * o, v[o:o + c + 1] + M.MARGIN, k, int(g[o:o + c].sum())) + ((np.nonzero(g[o:o + c])[0].tolist(),) if mask else ()))
    # S is constant up to .001 in the certificate: every claim below .001 is raised to the value there (weaker, so nothing to pay in Lean). Without this the step from the
    # first run to the second makes mkV lift the whole cell [0, .001] by 2.6 (.2 per side in Phi / 13)
    x1 = .001 * 2 ** 25; at = lambda q: float(np.interp(x1, q[1] + 2 * q[0] * np.arange(len(q[2])), q[2])) if q[1] <= x1 <= q[1] + 2 * q[0] * (len(q[2]) - 1) else -1e9
    t = max(at(q) for q in out)
    for q in out:
        x = q[1] + 2 * q[0] * np.arange(len(q[2])); q[2][x <= x1] = np.maximum(q[2][x <= x1], t)
    if fix:
        for (a, rc), y in FIX.items():
            for q in out:
                i, r = divmod(rc - a - q[1], 2 * a)
                if q[0] == a and r == 0 and 0 <= i < len(q[2]) - 1: q[2][i] = max(q[2][i], (y[0] + 1.5) * KS / 2 ** 25); q[2][i + 1] = max(q[2][i + 1], (y[1] + 1.5) * KS / 2 ** 25)
    return out
if __name__ == '__main__':
    R = all_runs(); print(len(R), 'runs', sum(len(r[2]) - 1 for r in R), 'cells, guessed', sum(r[4] for r in R)); [print(r[3], r[0], r[1], len(r[2]) - 1, r[4], np.round(r[2][:2], 4)) for r in R[::12]]
