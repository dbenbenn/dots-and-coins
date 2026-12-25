"""tests of disjoint.html (39 points) and forty.html (40), run by publish.sh"""
import asyncio, pathlib, os, subprocess, json, re, sys
from fractions import Fraction as F
if 'PLAYWRIGHT_BROWSERS_PATH' not in os.environ:
    try: os.environ.update(l.split('=', 1) for l in subprocess.run(['systemctl', '--user', 'show-environment'], capture_output=True, text=True).stdout.splitlines() if l.startswith('PLAYWRIGHT'))
    except OSError: pass
from playwright.async_api import async_playwright
NAME, N, SC, NEAR = {'forty': ('forty', 40, 256, '1.00015'), 'disjoint': ('disjoint', 39, 2048, '1.00024')}[sys.argv[1]]
FILE = pathlib.Path(__file__).with_name(NAME + '.html').resolve(); URL = FILE.as_uri()
D = json.loads(re.search(r'const DATA=(\{.*?\});', FILE.read_text()).group(1)); P = [(F(x, SC), F(y, SC)) for x, y in D['P']]; assert len(set(P)) == N
def exact(C, idx, r=F(1)):
    C = [(F(str(x)), F(str(y))) for x, y in C]
    return all((a[0]-b[0])**2 + (a[1]-b[1])**2 >= 4 for i, a in enumerate(C) for b in C[:i]) and all(any((P[i][0]-x)**2 + (P[i][1]-y)**2 < r*r for x, y in C) for i in idx)
assert all(exact(C, [i for i in range(N) if i != k]) for k, C in enumerate(D['covers'])); assert exact(D['near'], range(N), F(NEAR)); print(NAME, 'all', N, 'covers of', N-1, 'points exact; closest arrangement within', NEAR)
async def main():
    async with async_playwright() as p:
        b = await p.chromium.launch(); errs = []
        pg = await b.new_page(viewport={'width': 1100, 'height': 1250}); pg.on('pageerror', lambda e: errs.append(str(e))); await pg.goto(URL); await pg.wait_for_timeout(400); await pg.screenshot(path=f'/tmp/{NAME}1.png')
        say = lambda: pg.inner_text('#say')
        frame = lambda: pg.wait_for_timeout(60)
        print('start:', await say()); A = await pg.locator('#a').bounding_box(); u = A['width']/4.8; X = lambda x, y: (A['x'] + A['width']/2 + u*x, A['y'] + A['height']/2 - u*y)
        for k in range(N):
            await pg.click('#next'); await frame(); assert await pg.evaluate('out') == k and f'{N-1} of {N}' in await say(), k
        await pg.click('#reset'); await frame()
        for k in (0, 11, N-1):   # clicking a point leaves it out
            await pg.mouse.click(*X(float(P[k][0]), float(P[k][1]))); await frame(); assert await pg.evaluate('out') == k, k
        await pg.screenshot(path=f'/tmp/{NAME}2.png')
        await pg.click('#near'); await frame(); print('closest:', await say(), await pg.inner_text('#more')); await pg.screenshot(path=f'/tmp/{NAME}3.png')
        # random drags in both modes: never an overlap, never all covered
        r = await pg.evaluate("""()=>{let s=1;const rnd=()=>(s=(s*16807)%2147483647)/2147483647;let gap=9,best=0,none=0,slow=0;for(const m of[true,false]){$('push').checked=m;for(let n=0;n<4000;n++){if(n%40==0)C=copy(n%80?DATA.covers[n/40%P.length]:DATA.near);if(n%40==20){const c=slide([rnd()*5-2.5,rnd()*3-1.5],C);if(c)C.push(c)}
          const k=Math.floor(rnd()*C.length),w=n%2?.02:3,t0=performance.now(),N=move(C,k,[C[k][0]+w*(rnd()-.5),C[k][1]+w*(rnd()-.5)]);slow=Math.max(slow,performance.now()-t0);if(!N){none++;continue}C=N;gap=Math.min(gap,gaps(C));best=Math.max(best,dist(C).filter(d=>d[0]<1).length)}}$('push').checked=true;return{gap,best,none,slow}}"""); print(r); assert r['gap'] >= 2 - 1e-12 and r['best'] <= N-1 and r['none'] == 0 and r['slow'] < 60
        await pg.click('#reset'); await frame(); c0 = await pg.evaluate('copy(C)')
        await pg.mouse.move(*X(*c0[0])); await pg.mouse.down(); await pg.mouse.move(*X(c0[0][0] + .7, c0[0][1]), steps=6); await frame(); c1 = await pg.evaluate('copy(C)'); print('pushed', c0, '->', [[round(v, 3) for v in c] for c in c1]); assert abs(c1[0][0] - c0[0][0] - .7) < .01 and c1[2] != c0[2]
        await pg.mouse.move(*X(*c0[0]), steps=6); await frame(); c2 = await pg.evaluate('copy(C)'); assert max(abs(a - b) for x, y in zip(c0, c2) for a, b in zip(x, y)) < 1e-6; await pg.mouse.up()
        await pg.mouse.move(*X(-1.5, -.2)); await pg.mouse.down(); await pg.mouse.move(A['x'] - 250, A['y'] + 300, steps=6); await pg.mouse.up(); await frame(); assert await pg.evaluate('C.length') == 2; await pg.click('#undo'); await frame(); assert await pg.evaluate('C.length') == 3
        await pg.click('#del'); await pg.click('#add'); await frame(); assert await pg.evaluate('C.length') == 3 and await pg.evaluate('gaps(C)') >= 2
        await pg.click('#reset'); await pg.mouse.dblclick(*X(-1.6, 1.5)); await frame(); print('double-click:', await pg.evaluate('C.length')); assert await pg.evaluate('C.length') == 4
        await pg.focus('#a'); s = await pg.evaluate('[...C[sel]]'); await pg.keyboard.press('ArrowLeft'); await frame(); t = await pg.evaluate('[...C[sel]]'); assert abs(t[0] - s[0] + .02) < 1e-9
        for w, dark in ((390, 'dark'), (390, 'light'), (820, 'dark')):
            m = await b.new_page(viewport={'width': w, 'height': 844}, color_scheme=dark, device_scale_factor=2); m.on('pageerror', lambda e: errs.append(str(e))); await m.goto(URL); await m.click('#next'); await m.wait_for_timeout(300); await m.screenshot(path=f'/tmp/{NAME}-{w}-{dark}.png', full_page=True); sw = await m.evaluate('document.documentElement.scrollWidth'); print('width', w, sw); assert sw <= w
        print('errors', errs); assert not errs; await b.close()
asyncio.run(main())
