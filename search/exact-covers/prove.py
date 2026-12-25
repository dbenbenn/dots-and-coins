"""exact check of a candidate file: traces of a unit disk on Q itself, then exhaustive exact-cover search (ec)"""
import sys, json, subprocess, time
from traces import *
f = sys.argv[1]; r = json.load(open(f)); Q = [tuple(x) for x in r['Q']]; n = len(Q); T = sorted(traces(Q, tuple(r['form']), r['Rn'], r['Rd'])); W = (n+63)//64
F = lambda m: ' '.join('%x' % ((m >> (64*k)) & (2**64-1)) for k in range(W)); t = time.time()
o = subprocess.run(['./ec'], input='%d %d %d\n' % (n, W, len(T)) + '\n'.join(map(F, T + [(1 << n) - 1])) + '\n', capture_output=True, text=True).stdout.strip()
v = {'0': 'NON-COVERABLE (exact)', '1': 'coverable'}.get(o[:1], 'error'); print('PROVE', f, n, 'points:', v, o[-60:], flush=True)
open('proofs.jsonl', 'a').write(json.dumps(dict(file=f, n=n, verdict=v, out=o)) + '\n')
