"""exact verdict on a candidate by Bundo-Nakai's verifier (fast variant)"""
import sys, json, os, subprocess
from fractions import Fraction as F
from cover import check
f = sys.argv[1]; r = json.load(open(f)); P = [(F(round(x*10**7), 10**7), F(round(y*10**7), 10**7)) for x, y in r['Q']]
v = check(P); s = v[0] if isinstance(v, tuple) else v; s = s.get('status') if isinstance(s, dict) else s
print('PROVE', f, len(P), 'points:', s, flush=True); open('proofs.jsonl', 'a').write(json.dumps(dict(file=f, n=len(P), verdict=str(s))) + '\n')
