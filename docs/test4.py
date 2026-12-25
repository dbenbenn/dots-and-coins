"""tests of exact.html (run by publish.sh)"""
import asyncio, pathlib, os, subprocess, json, re
from fractions import Fraction as F
if 'PLAYWRIGHT_BROWSERS_PATH' not in os.environ:
    try: os.environ.update(l.split('=', 1) for l in subprocess.run(['systemctl', '--user', 'show-environment'], capture_output=True, text=True).stdout.splitlines() if l.startswith('PLAYWRIGHT'))
    except OSError: pass
from playwright.async_api import async_playwright
FILE = pathlib.Path(__file__).with_name('exact.html').resolve(); URL = FILE.as_uri()
D = json.loads(re.search(r'const DATA=(\{.*?\});', FILE.read_text()).group(1)); Q = D['Q']; assert len({tuple(q) for q in Q}) == 132
ROWS = [[6,8,10,13,15],[1,3,4,5,8,10,11,12,13,19],[-1,2,3,4,5,6,8,9,10,11,13,14,15],[1,2,3,5,6,7,8,9,10,11,12,13,14,15,17],[-2,1,2,3,4,6,8,9,11,12,13,14],[-2,0,1,2,4,6,7,10,11,12,13,14,17],[0,1,2,3,4,6,7,8,9,12,13],[-3,-1,0,2,4,5,7,9,10,12,13,15],[-4,-1,0,1,2,3,5,7,8,9,10,11,12,13],[-3,-1,0,1,2,3,4,5,6,7,8,10,11,12,15],[1,3,4,6,7,8],[0,1,4,6,8,10]]  # P132 of the Lean statement
def count(C): return [sum((F(str(a))-x)**2 + (F(str(a))-x)*(F(str(b))-y) + (F(str(b))-y)**2 < 49 for a, b in C) for x, y in Q]
N = [count(C) for C in D['covers']]; assert len(N) == 132 and all(all(v == 1 for k, v in enumerate(c) if k != i) and c[i] != 1 for i, c in enumerate(N)); print('all 132 exact covers of 131 points verified in rational arithmetic')
assert {tuple(q) for q in Q} == {(x, y) for y, r in enumerate(ROWS) for x in r}; print('the points are those of the Lean statement')
async def main():
    async with async_playwright() as p:
        b = await p.chromium.launch(); errs = []
        pg = await b.new_page(viewport={'width': 1100, 'height': 1250}); pg.on('pageerror', lambda e: errs.append(str(e))); await pg.goto(URL); await pg.wait_for_timeout(400); await pg.screenshot(path='/tmp/e1.png')
        say = lambda: pg.inner_text('#say'); frame = lambda: pg.wait_for_timeout(50)
        print('start:', await say(), await pg.inner_text('#more')); A = await pg.locator('#a').bounding_box(); u = A['width']/5.4; X = lambda x, y: (A['x'] + A['width']/2 + u*x, A['y'] + A['height']/2 - u*y)
        assert N == await pg.evaluate('DATA.covers.map(count)')
        for k in range(132): await pg.click('#next'); await frame(); assert await pg.evaluate('out') == k and '131 of 132' in await say(), k
        await pg.click('#prev'); await frame(); assert await pg.evaluate('out') == 130
        await pg.click('#reset'); await frame(); pts = await pg.evaluate('P')
        for k in (0, 50, 131, 97): await pg.mouse.click(*X(*pts[k])); await frame(); assert await pg.evaluate('out') == k, k
        await pg.mouse.move(5, 5); await frame(); await pg.screenshot(path='/tmp/e2.png')
        r = await pg.evaluate("""()=>{let s=1,m=0;const rnd=()=>(s=(s*16807)%2147483647)/2147483647;for(let i=0;i<20000;i++){const D=copy(DATA.covers[i%132]);const c=D[Math.floor(rnd()*D.length)],w=i%2?.02:1;c[0]+=w*(rnd()-.5);c[1]+=w*(rnd()-.5);m=Math.max(m,once(D))}return m}"""); print('best of 20000 random changes', r); assert r <= 131
        await pg.click('#reset'); await frame(); c = await pg.evaluate('xy(C[0])')
        async def dragby(dx, dy): await pg.mouse.move(*X(*c)); await pg.mouse.down(); await pg.mouse.move(*X(c[0]+dx, c[1]+dy), steps=8); await pg.mouse.up(); await frame(); d = await pg.evaluate('xy(C[0])'); return [d[0]-c[0], d[1]-c[1]]
        v = await dragby(.3, -.2); print('drag', v); assert abs(v[0]-.3) < .01 and abs(v[1]+.2) < .01; await pg.click('#undo'); await frame()
        await pg.keyboard.down('Shift'); v = await dragby(.3, -.2); await pg.keyboard.up('Shift'); print('slow drag', v); assert abs(v[0]-.03) < .02 and abs(v[1]+.02) < .02; await pg.click('#undo')
        await pg.mouse.move(*X(*c)); await pg.mouse.down(); await pg.mouse.move(A['x'] - 250, A['y'] + 300, steps=5); await pg.mouse.up(); await frame(); assert await pg.evaluate('C.length') == 2; await pg.click('#undo'); await frame(); assert await pg.evaluate('C.length') == 3
        await pg.click('#del'); await pg.click('#add'); await frame(); assert await pg.evaluate('C.length') == 3; print('after remove and add:', await say())
        await pg.click('#reset'); await pg.mouse.dblclick(*X(2.4, 1.6)); await frame(); assert await pg.evaluate('C.length') == 4
        await pg.focus('#a'); s = await pg.evaluate('xy(C[sel])'); await pg.keyboard.press('ArrowLeft'); await frame(); t = await pg.evaluate('xy(C[sel])'); assert abs(t[0]-s[0]+.02) < 1e-9
        for w, sch in ((390, 'dark'), (390, 'light'), (820, 'dark')):
            m = await b.new_page(viewport={'width': w, 'height': 844}, color_scheme=sch, device_scale_factor=2); m.on('pageerror', lambda e: errs.append(str(e))); await m.goto(URL); await m.wait_for_timeout(300); await m.screenshot(path=f'/tmp/e-{w}-{sch}.png', full_page=True); sw = await m.evaluate('document.documentElement.scrollWidth'); print('width', w, sw); assert sw <= w
        print('errors', errs); assert not errs; await b.close()
asyncio.run(main())
