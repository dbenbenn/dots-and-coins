"""kinks.py K N : losses of S just above lattice distances in (4, 56) and at random distances beyond 4 (part K of N), schedule of sched.py"""
import random, subprocess, sys, math, concurrent.futures as cf
from sched import SEG, U
K, N = map(int, sys.argv[1:3]); random.seed(5)
D = sorted({4 * (a * a + a * b + b * b) for a in range(30) for b in range(30)}); D = [d for d in D if 17 < d < 3130]
R = [math.sqrt(d) for d in D if d < 200] + [math.sqrt(d) for d in random.sample([d for d in D if d > 200], 8)]
pts = [r + e for r in R for e in (.0002,)] + [random.uniform(4.2, 56) for _ in range(16)]
pts = pts[K::N]; cells = []
for r in pts:
    S = next(s for s in SEG if s[3] > r * U); i = int((r * U - S[2]) // (2 * S[1])); cells.append((S[1], S[4], S[2] + 2 * S[1] * i + S[1]))
cmd = ['timeout', '100', 'stdbuf', '-oL', 'build/bench', '7', '0', '0', '9', 'cells'] + [f'{a}:' + ':'.join(map(str, t)) + f':{rc}' for a, t, rc in cells]
p = subprocess.Popen(cmd, stdout=subprocess.PIPE, text=True)
R = subprocess.run(['../proto/ref', '1000', '900'] + [repr(c[2] / U) for c in cells], capture_output=True, text=True, env={'OMP_NUM_THREADS': '1'}).stdout.splitlines()
out = [l.split() for l in p.stdout.read().splitlines() if l.startswith('cell')]
for (a, t, rc), o, s in zip(cells, out, R): print(f'r {rc / U:.5f} loss {float(o[2]) - float(s.split()[-1]):.3f} ms {o[4]}')
