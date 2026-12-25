"""σ upper bound: windows of many point lattices -> trim to small non-coverable sets -> exact proof of anything <= TARGET-1.
usage: sweep.py SECONDS_PER_DESIGN HOURS [first design index]. Designs: LIST first, then random ones for ever."""
import subprocess, math
from sig import *
from fractions import Fraction
TARGET = 43; F6 = 10**7; q6 = lambda v: round(v*F6)/F6
def log(*a): print(time.strftime('%d %H:%M'), *a, flush=True)
def lattice(v1, v2, W, H, ox, oy, shape):
    out = []; m = int(9/min(math.hypot(*v1), math.hypot(*v2)))
    for i in range(-m, m+1):
        for j in range(-m, m+1):
            x, y = i*v1[0] + j*v2[0] + ox, i*v1[1] + j*v2[1] + oy
            if shape == 'box': k = abs(x) <= W/2 + 1e-9 and abs(y) <= H/2 + 1e-9
            elif shape == 'disc': k = math.hypot(x, y) <= W/2 + 1e-9
            else: k = max(abs(x*math.cos(t) + y*math.sin(t)) for t in (0, math.pi/3, 2*math.pi/3)) <= W/2 + 1e-9
            if k: out.append((round(x*F7)/F7, round(y*F7)/F7))
    return sorted(out)
F7 = 10**7; R3 = 3**.5/2
def design(d):
    """(kind, a, b, W, H, ox, oy, shape, group): rows of step a at distance b (brick: every other row shifted by a/2); window W x H"""
    k, a, b, W, H, ox, oy, shape, g = d
    if (ox, oy) == ('t', 't'): ox, oy = 0., 2/3*b                                         # a triangle center of the triangular lattice
    else: ox, oy = ox*a, oy*b
    return lattice((a, 0), (0, b) if k == 'rect' else (a/2, b), W, H, ox, oy, shape)
L = []
for a in (.25, .2525, .251): L.append(('rect', a/2, a/2, 2.0, 1.0, 0, 0, 'box', 'D2'))    # contains the 43-point set at a = 1/4
for a in (.25, .2525): L += [('rect', a/2, a/2, 2.5, 1.5, 0, 0, 'box', 'D2'), ('rect', a/2, a/2, 2.0, 1.0, 0, 0, 'box', 'C2'), ('rect', a/2, a/2, 2.0, 1.25, 0, .5, 'box', 'D2'), ('rect', a/2, a/2, 2.0, 1.0, .5, 0, 'box', 'D2'),
                             ('rect', a/2, a/2, 1.75, 1.75, 0, 0, 'box', 'D4'), ('rect', a/2, a/2, 1.75, 1.75, .5, .5, 'disc', 'D4'), ('rect', a, a, 3.0, 2.0, 0, 0, 'box', 'D2'), ('rect', a, a, 2.75, 1.75, .5, .5, 'box', 'D2')]
for s in (.268, .26, .25, .28, .24, .30):
    for f in (1, 2):
        for g, o in (('D2', (0, 0)), ('D6', (0, 0)), ('D3b', ('t', 't')), ('C2', (0, 0)), ('C3', (0, 0))):
            W = (2.8 if f == 1 else 2.4); L.append(('brick', s/f, s*R3/f, W, 1.7 if f == 1 else 1.3, *o, 'box' if g in ('D2', 'C2') else 'disc', g))
def rand_design(r):
    f = r.choice([1, 2, 2, 3]); k = str(r.choice(['rect', 'brick', 'tri', 'sq'])); a, b = r.uniform(.2, .32, 2)/f; W = r.uniform(2.1, 3.0); H = r.uniform(1., 1.9); o = [(0, 0), (.5, 0), (0, .5), (.5, .5)][r.integers(4)]; sh, g = 'box', str(r.choice(['D2', 'D2', 'C2']))
    if k == 'tri':
        k, b = 'brick', a*R3
        if r.random() < .6: sh = 'disc'; g = str(r.choice(['D6', 'D3b', 'C3', 'C6', 'D3'])); o = ('t', 't') if g == 'D3b' else (0, 0)
    elif k == 'sq':
        k, b = 'rect', a
        if r.random() < .4: sh = 'disc'; g = str(r.choice(['D4', 'C4'])); o = [(0, 0), (.5, .5)][r.integers(2)]
    if k == 'brick' and sh == 'box': o = (0, 0)
    return (k, round(float(a), 5), round(float(b), 5) if b != a*R3 else float(b), round(float(W), 2), round(float(H), 2), *[x if isinstance(x, str) else float(x) for x in o], sh, g)
def prove(rec):
    f = f"cand/{rec['size']}_{int(time.time())}.json"; json.dump(rec, open(f, 'w')); subprocess.Popen(['nice', '-n', '15', 'python3', 'prove.py', f], start_new_session=True)
def one(d, sec):
    from sihs import solve
    XY = design(d); n = len(XY)
    if n > 480 or n < 30: return dict(status='size', n=n)
    def got(q, sz):
        rec = dict(design=d, size=sz, Q=[XY[i] for i in np.nonzero(q)[0]]); open('sets.jsonl', 'a').write(json.dumps(rec) + '\n')
        if sz < TARGET: log('  *** candidate', sz); prove(rec)
    r = solve(XY, sec, target=TARGET, log=log, seed=int(time.time()) % 10**6, on_best=got, group=d[-1]); r['n'] = n; return r
if __name__ == '__main__':
    os.makedirs('cand', exist_ok=True); sec, hours = float(sys.argv[1]), float(sys.argv[2]); t0 = time.time(); r = np.random.default_rng(int(t0)); i = 0; cnt = {}
    done = {json.dumps(json.loads(l)['design']) for l in open('done.jsonl')} if os.path.exists('done.jsonl') else set()
    while time.time() - t0 < hours*3600:
        if i < len(L): d = L[i]
        else:
            rows = [json.loads(l) for l in open('done.jsonl')]; good = sorted([x for x in rows if x['status'] in ('time', 'optimal', 'pruned', 'FOUND')], key=lambda x: (x['lb'], x.get('best') or 99))[:12]
            if good and r.random() < .5:       # vary the spacing or window of a design with a low bound
                d = list(good[r.integers(len(good))]['design']); q = d[2]/d[1]; same = abs(q - 1) < 1e-6 or abs(q - R3) < 1e-6; d[1] = round(d[1]*float(r.uniform(.96, 1.04)), 5); d[2] = d[1]*q if same else round(d[2]*float(r.uniform(.96, 1.04)), 5); d[3] = round(d[3] + float(r.uniform(-.2, .3)), 2); d[4] = round(d[4] + float(r.uniform(-.2, .3)), 2); d = tuple(d)
            else: d = rand_design(r)
        i += 1
        if json.dumps(d) in done: continue
        try: b = one(d, sec)
        except Exception as e: b = dict(status='error', err=repr(e)[:200])
        cnt[b['status']] = cnt.get(b['status'], 0) + 1; log(f'DESIGN {i}:', d, '->', b); open('done.jsonl', 'a').write(json.dumps(dict(design=d, **b)) + '\n')
        if i % 10 == 0: log('SO FAR', cnt)
