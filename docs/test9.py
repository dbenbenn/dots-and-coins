"""tests of sixteen.html (run by publish.sh): every set draws with its points, local links exist, no overflow"""
import asyncio, pathlib, os, subprocess, re
if 'PLAYWRIGHT_BROWSERS_PATH' not in os.environ:
    try: os.environ.update(l.split('=', 1) for l in subprocess.run(['systemctl', '--user', 'show-environment'], capture_output=True, text=True).stdout.splitlines() if l.startswith('PLAYWRIGHT'))
    except OSError: pass
from playwright.async_api import async_playwright
F = pathlib.Path(__file__).with_name('sixteen.html'); URL = F.resolve().as_uri()
for h in set(re.findall(r'href="([^"]+)"', F.read_text())):
    if not h.startswith('http'): assert (F.parent/('index.html' if h == './' else h)).exists(), h
async def main():
    async with async_playwright() as p:
        b = await p.chromium.launch(); errs = []; g = await b.new_page(viewport=dict(width=1100, height=900)); g.on('pageerror', lambda e: errs.append(str(e))); await g.goto(URL); await g.wait_for_timeout(400)
        n = await g.evaluate('SETS.map(s=>s.p.length)'); assert n == [16, 16, 16, 16, 16, 17], n
        assert await g.evaluate('SETS.every(s=>s.p.every((a,i)=>s.p.every((c,j)=>i==j||Math.hypot(a[0]-c[0],a[1]-c[1])>1e-4)))'), 'coincident points'
        for i in range(6):
            await g.locator('#bs button').nth(i).click(); await g.wait_for_timeout(60)
            o = await g.evaluate("(()=>{const e=document.getElementById('c'),d=e.getContext('2d').getImageData(0,0,e.width,e.height).data;let n=0;for(let k=0;k<d.length;k+=4)if(d[k+2]>d[k]+60)n++;return[n,document.getElementById('note').textContent.length,document.querySelectorAll('#bs [aria-pressed=true]').length]})()"); print('set', i, 'blue pixels, note, pressed', o); assert o[0] > 40 and o[1] > 40 and o[2] == 1
        assert not errs, errs
        for w in (390, 320):
            q = await b.new_page(viewport=dict(width=w, height=844), color_scheme='dark'); q.on('pageerror', lambda e: errs.append(str(e))); await q.goto(URL); await q.wait_for_timeout(300); x = await q.evaluate('document.documentElement.scrollWidth'); print('phone width', x); assert x <= w
        assert not errs, errs; await b.close()
asyncio.run(main())
