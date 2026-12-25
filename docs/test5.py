"""tests of turned.html (run by publish.sh)"""
import asyncio, pathlib, os, subprocess, json, re, math
if 'PLAYWRIGHT_BROWSERS_PATH' not in os.environ:
    try: os.environ.update(l.split('=', 1) for l in subprocess.run(['systemctl', '--user', 'show-environment'], capture_output=True, text=True).stdout.splitlines() if l.startswith('PLAYWRIGHT'))
    except OSError: pass
from playwright.async_api import async_playwright
FILE = pathlib.Path(__file__).with_name('turned.html').resolve(); URL = FILE.as_uri()
D = json.loads(re.search(r'const DATA=(\{.*?\});', FILE.read_text()).group(1)); N, S3 = D['N'], 3**.5; P = [(a/N, S3*b/N) for a, b in D['Q']]; n = len(P); C = D['cover']; assert len(set(P)) == n
assert all(min(math.dist(p, c) for c in C) < 1 - 1e-6 for p in P) and all(math.dist(c, d) > 2 + 1e-6 for i, c in enumerate(C) for d in C[:i]); print(len(C), 'disjoint disks cover all', n, 'points')
def far(z):  # distances to the nearest center, computed apart from the page: all centers in a big window
    c, s = math.cos(z[0]), math.sin(z[0]); L = [(z[1]+c*(2*i+j)-s*S3*j, z[2]+s*(2*i+j)+c*S3*j) for i in range(-9, 10) for j in range(-7, 8)]; return [min(math.dist(p, l) for l in L) for p in P]
for i, z in enumerate(D['near']): d = far(z); assert d[i] >= 1 and all(v < 1 - 1e-4 for k, v in enumerate(d) if k != i), i
print('each point can be the only one left out; closest to all:', max(far(D['best']))); assert max(far(D['best'])) >= 1
async def main():
    async with async_playwright() as p:
        b = await p.chromium.launch(); errs = []; pg = await b.new_page(viewport={'width': 1100, 'height': 1250}); pg.on('pageerror', lambda e: errs.append(str(e))); await pg.emulate_media(reduced_motion='reduce'); await pg.goto(URL); await pg.wait_for_timeout(300); await pg.screenshot(path='/tmp/t1.png')
        fr = lambda: pg.wait_for_timeout(60); say = lambda: pg.inner_text('#say'); A = await pg.locator('#a').bounding_box(); u = A['width']/5.4; X = lambda x, y: (A['x']+A['width']/2+u*x, A['y']+A['height']/2-u*y); print('start:', await say(), await pg.inner_text('#more'))
        r = await pg.evaluate('DATA.near.concat([DATA.best,START]).map(worst)'); assert all(abs(a-max(far(z))) < 1e-9 for a, z in zip(r, D['near']+[D['best']]))
        for k in range(n): await pg.click('#next'); await fr(); assert await pg.evaluate('out') == k and f'{n-1} of {n}' in await say(), k
        await pg.click('#prev'); await fr(); assert await pg.evaluate('out') == n-2; await pg.screenshot(path='/tmp/t2.png')
        await pg.click('#near'); await fr(); print('closest:', await say(), await pg.inner_text('#more')); await pg.screenshot(path='/tmp/t3.png')
        await pg.click('#free'); await fr(); assert f'All {n}' in await say(); await pg.screenshot(path='/tmp/t4.png'); await pg.click('#free'); await fr()
        await pg.click('#reset'); await fr(); z = await pg.evaluate('z')
        for k in (0, n//2, n-1): await pg.mouse.click(*X(*P[k])); await fr(); assert await pg.evaluate('out') == k, k
        await pg.click('#reset'); await fr(); z = await pg.evaluate('z'); await pg.mouse.move(*X(-1.6, 1.4)); await pg.mouse.down(); await pg.mouse.move(*X(-1.4, 1.3), steps=6); await fr(); w = await pg.evaluate('z'); await pg.mouse.up(); assert abs(w[1]-z[1]-.2) < .01 and abs(w[2]-z[2]+.1) < .01 and w[0] == z[0]
        await pg.click('#reset'); await fr(); await pg.keyboard.down('Shift'); await pg.mouse.move(*X(1.6, 0)); await pg.mouse.down(); await pg.mouse.move(*X(1.6*math.cos(.2), 1.6*math.sin(.2)), steps=6); await pg.mouse.up(); await pg.keyboard.up('Shift'); await fr(); w = await pg.evaluate('z'); print('turned by', w[0]-z[0]); assert abs(w[0]-z[0]-.2) < .01
        await pg.click('#reset'); await fr(); f0 = await pg.evaluate('worst(z)'); await pg.click('#imp'); await fr(); f1 = await pg.evaluate('worst(z)'); print('improve', f0, f1); assert 1 <= f1 < f0
        await pg.click('#reset'); await pg.fill('#rot', '40'); await fr(); assert abs(await pg.evaluate('norm(z)[0]/DEG') - 40) < 1e-6 and '40.00' in await pg.inner_text('#deg')
        await pg.focus('#a'); z = await pg.evaluate('z'); await pg.keyboard.press('ArrowLeft'); await pg.keyboard.press(','); await fr(); w = await pg.evaluate('z'); assert abs(w[0]-z[0]-.01) < 1e-9
        m = await pg.evaluate("""()=>{let s=1,m=9;const r=()=>(s=(s*16807)%2147483647)/2147483647;for(let i=0;i<60;i++)m=Math.min(m,worst(improve([r()*1.05,2*r(),2*r()])));for(let i=0;i<300000;i++)m=Math.min(m,worst([r()*1.05,2*r(),2*S3*r()]));return m}"""); print('best of 60 improvements and 300000 random positions', m); assert m >= 1
        for w, sch in ((390, 'dark'), (390, 'light'), (820, 'dark')):
            q = await b.new_page(viewport={'width': w, 'height': 844}, color_scheme=sch, device_scale_factor=2); q.on('pageerror', lambda e: errs.append(str(e))); await q.goto(URL); await q.wait_for_timeout(300); await q.screenshot(path=f'/tmp/t-{w}-{sch}.png', full_page=True); sw = await q.evaluate('document.documentElement.scrollWidth'); print('width', w, sw); assert sw <= w
        print('errors', errs); assert not errs; await b.close()
asyncio.run(main())
