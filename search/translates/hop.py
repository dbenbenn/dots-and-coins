"""Basin hopping: maximize f(X) over n-point sets X.  SPEC=13:4,14:2 python3 hop.py OUT.jsonl HOURS  (n:chains, ...)"""
import sys, os, json, time, numpy as np, multiprocessing as mp, tor, fast as slp

def chain(a):
    cid, n, X0, hours, out, q = a
    rng = np.random.default_rng(cid)
    X, f = slp.polish(np.array(X0), iters=400); best = f; t_end = time.time() + 3600 * hours; step = 0
    q.put((cid, n, step, f, best, X.tolist()))
    while time.time() < t_end:
        step += 1
        Y = X.copy(); mv = rng.random()
        if mv < 0.4:  # relocate 1-2 points
            for k in rng.choice(n, rng.integers(1, 3), replace=False): Y[k] = rng.random(2) @ tor.E
        elif mv < 0.8:
            Y += rng.normal(0, 0.04, Y.shape)
        else:  # move one point by a larger jump
            k = rng.integers(n); Y[k] += rng.normal(0, 0.3, 2)
        Y, g = slp.polish(Y, iters=300)
        if g > f - 0.0005 * rng.random():
            X, f = Y, g
        best = max(best, f)
        q.put((cid, n, step, g, best, X.tolist()))
    return cid

if __name__ == '__main__':
    out, hours = sys.argv[1], float(sys.argv[2])
    g = np.random.default_rng(int(time.time()))
    spec = [tuple(map(int, x.split(':'))) for x in os.environ['SPEC'].split(',')]
    starts = [(n, (g.random((n, 2)) @ tor.E).tolist()) for n, k in spec for _ in range(k)]
    m = mp.Manager(); q = m.Queue()
    args = [(i, n, X, hours, out, q) for i, (n, X) in enumerate(starts)]
    P = mp.Pool(len(args)); res = P.map_async(chain, args)
    best = {}; steps = {}; t0 = time.time()
    with open(out, 'a') as fo:
        while not (res.ready() and q.empty()):
            try: cid, n, step, g, b, X = q.get(timeout=30)
            except Exception: continue
            fo.write(json.dumps(dict(cid=cid, n=n, step=step, f=g, best=b, X=X)) + '\n'); fo.flush()
            best[cid] = (n, b); steps[cid] = step
            if g >= 1: open('HITS.jsonl', 'a').write(json.dumps(dict(cid=cid, n=n, f=g, X=X)) + '\n')
            bn = {}
            for c, (nn, bb) in best.items(): bn[nn] = max(bn.get(nn, 0), bb)
            print('%.2f h, %d hops, best: ' % ((time.time() - t0)/3600, sum(steps.values())) + ', '.join('n=%d %.6f' % (k, v) for k, v in sorted(bn.items())), end='\r', flush=True)
    print()
