"""Schedule of runs of cells for S: (strip, level, level of strip, level of M), half width a, begin, end (unit 2^-25), tolerances N, L, M (10^12).
sched.py : samples cells of every segment with build/bench and compares with proto/ref (loss in the unit of S)."""
import random, subprocess, sys, concurrent.futures as cf
U = 2 ** 25
P = lambda x, a: int(round(x * U / (2 * a))) * 2 * a          # multiple of the cell width
SEG = []
def seg(env, a, end, tol):
    b = SEG[-1][3] if SEG else 0
    if a > 336: assert b % 1 == 0
    n = -(-(end - b) // (2 * a)); SEG.append((env, a, b, b + 2 * a * n, tol, n))
S7, S5, S4, S3, S2, S1, S0 = [(7, 6, s, l, 9) for s, l in ((7, 6), (5, 7), (4, 7), (3, 7), (2, 7), (1, 7), (0, 0))]
B = S0
T1 = (200, 1000, 200); T2 = (500, 4000, 500)
seg(S7, 336, 672, T1); seg(S7, 1, 2048, T1); seg(S7, 4, 8192, T1); seg(S7, 16, 61440, T1); seg(S5, 64, 245760, T1); seg(S4, 128, 491520, T1)
seg(S3, 256, 950000, T1); seg(S2, 512, 1900000, T1); seg(S1, 1024, 3700000, T1)
seg(S0, 4096, U // 2, T1); seg(B, 8192, int(1.999 * U), T2)
def below(c):
    """graded cells up to the integer distance c: the bound jumps in the cell that touches c, however narrow it is"""
    for a, d in ((1024, 2048), (256, 512), (64, 128), (16, 0)): seg(S0, a, c * U - d, T1)
    assert SEG[-1][3] == c * U
def kink(c, w1, w2):
    seg(S0, 1024, int((c + w1) * U), T1); seg(S0, 2048, int((c + w2) * U), T1)
below(2); kink(2, .06, .2); seg(B, 8192, int(3.46 * U), T2); kink(12 ** .5, .03, .08); seg(B, 8192, int(3.997 * U), T2); below(4); kink(4, .05, .15)
seg(B, 4096, 12 * U, T2); seg(B, 4096, 30 * U, T2); seg(B, 8192, 56 * U + 16384, (1000, 8000, 1000))
if __name__ == '__main__':
    only = [int(x) for x in sys.argv[2].split(',')] if len(sys.argv) > 2 else range(1, len(SEG))
    random.seed(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
    jobs = {}
    for k, (env, a, b, e, tol, n) in enumerate(SEG):
        if k not in only: continue
        for i in (0, random.randrange(n)): jobs.setdefault(env, []).append((k, b + 2 * a * i + a))
    def run(env):
        out = []; groups = {}
        for k, rc in jobs[env]: groups.setdefault(k, []).append(rc)
        cmd = ['build/bench'] + [str(x) for x in (env[1], env[2], env[3], env[4])] + ['cells'] + [f'{SEG[k][1]}:' + ':'.join(map(str, SEG[k][4])) + ':' + ','.join(map(str, v)) for k, v in groups.items()]
        r = subprocess.run(cmd, capture_output=True, text=True, env={'LEAN_NUM_THREADS': '2'}).stdout.split('\n')
        return [(k, ) + tuple(l.split()) for (k, rc), l in zip([(k, x) for k, v in groups.items() for x in v], [l for l in r if l.startswith('cell')])]
    def ref(rc): return rc, float(subprocess.run(['../proto/ref', '1400', '1200', repr(rc / U)], capture_output=True, text=True, env={'OMP_NUM_THREADS': '1'}).stdout.split()[-1])
    with cf.ThreadPoolExecutor(8) as ex:
        R = dict(ex.map(ref, [rc for v in jobs.values() for _, rc in v])) if True else {}
    with cf.ThreadPoolExecutor(4) as ex: res = sorted(sum(ex.map(run, jobs), []), key=lambda t: (t[0], float(t[2])))
    tot = 0
    for k, _, rc, val, sl, ms in res:
        n = SEG[k][5]; print(f'{k:2d} env {SEG[k][0]} a {SEG[k][1]} n {n} r {float(rc) / U:.6f} S {float(val):.3f} loss {float(val) - R[int(rc)]:.3f} slope {float(sl):.3f} ms {ms}'); tot += n * float(ms) / 2
    print('cells', sum(s[5] for s in SEG), 'CPU hours (one thread) about', tot / 3.6e6)
