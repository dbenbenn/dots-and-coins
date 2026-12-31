"""tests of fifteen.html (run by publish.sh): the quadratics lie below the step for all counts among 15 points, the page draws, no overflow"""
import asyncio, pathlib, os, subprocess
if 'PLAYWRIGHT_BROWSERS_PATH' not in os.environ:
    try: os.environ.update(l.split('=', 1) for l in subprocess.run(['systemctl', '--user', 'show-environment'], capture_output=True, text=True).stdout.splitlines() if l.startswith('PLAYWRIGHT'))
    except OSError: pass
from playwright.async_api import async_playwright
URL = pathlib.Path(__file__).with_name('fifteen.html').resolve().as_uri()
async def main():
    async with async_playwright() as p:
        b = await p.chromium.launch(); errs = []; g = await b.new_page(viewport=dict(width=1100, height=900)); g.on('pageerror', lambda e: errs.append(str(e))); await g.goto(URL); await g.wait_for_timeout(400)
        m = await g.evaluate("()=>{let m=-9,t=0;for(let l=0;l<12;l++){let u=-9;for(let M=1;M<=14;M++)for(let N=0;N<=M;N++){const d=quad(l,M,N)-step(N);m=Math.max(m,d);u=Math.max(u,d)}if(u>-1e-3)t++}return[m,t,QI.length]}"); print('largest estimate minus step', m); assert m[0] <= 1e-12 and m[2] == 12 and m[1] == 12
        for l, M in ((1, 14), (3, 1), (12, 9)):
            await g.fill('#l', str(l)); await g.fill('#m', str(M)); await g.wait_for_timeout(60); n = await g.locator('#tb tr').count(); assert n == M+1, n
            o = await g.evaluate("(()=>{const e=document.getElementById('c'),d=e.getContext('2d').getImageData(0,0,e.width,e.height).data;let n=0,o=0;for(let k=0;k<d.length;k+=4){if(d[k+2]>d[k]+60)n++;if(d[k]>d[k+2]+60)o++}return[n,o]})()"); print('ring', l, 'M', M, 'blue, orange pixels', o); assert o[0] > 50 and (o[1] > 0) == (l <= 3)
        assert not errs, errs
        for w in (390, 320):
            q = await b.new_page(viewport=dict(width=w, height=844), color_scheme='dark'); q.on('pageerror', lambda e: errs.append(str(e))); await q.goto(URL); await q.wait_for_timeout(300); x = await q.evaluate('document.documentElement.scrollWidth'); print('phone width', x); assert x <= w
        assert not errs, errs; await b.close()
asyncio.run(main())
