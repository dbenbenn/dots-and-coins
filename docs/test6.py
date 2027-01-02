"""tests of index.html (run by publish.sh): local links and pictures exist, outside links answer, no overflow"""
import asyncio, pathlib, os, subprocess, re, urllib.request
if 'PLAYWRIGHT_BROWSERS_PATH' not in os.environ:
    try: os.environ.update(l.split('=', 1) for l in subprocess.run(['systemctl', '--user', 'show-environment'], capture_output=True, text=True).stdout.splitlines() if l.startswith('PLAYWRIGHT'))
    except OSError: pass
from playwright.async_api import async_playwright
D = pathlib.Path(__file__).resolve().parent; s = (D/'index.html').read_text()
for h in set(re.findall(r'(?:href|src|srcset)="([^"]+)"', s)):
    if h.startswith('#'): assert 'id="%s"' % h[1:] in s, h; continue
    if not h.startswith('http'):
        q, _, i = h.partition('#'); q = D/('index.html' if q == './' else q); assert q.exists() and (not i or 'id="%s"' % i in q.read_text()), h; continue
    try: code = urllib.request.urlopen(urllib.request.Request(h.split('#')[0], headers={'User-Agent': 'Mozilla/5.0'}), timeout=30).status
    except Exception as e: code = str(e)
    print(code, h)
    if 'prove2.me' in h or 'dbenbenn' in h: assert code == 200, h
async def main():
    async with async_playwright() as p:
        b = await p.chromium.launch()
        for w in (320, 390, 820, 1200):
            g = await b.new_page(viewport=dict(width=w, height=900)); err = []; g.on('pageerror', lambda e: err.append(str(e))); await g.goto((D/'index.html').as_uri())
            await g.evaluate('for(const i of document.images)i.loading="eager"'); await g.wait_for_timeout(300)
            sw, bad, top = await g.evaluate('[document.documentElement.scrollWidth,[...document.images].filter(i=>!i.naturalWidth||Math.abs(i.clientWidth/i.clientHeight-1.5)>.02).length,document.body.innerText.trim().split("\\n")[0]]')
            assert sw <= w and not bad and not err and top == 'How many dots can coins always cover?', (w, sw, bad, err, top)
        await b.close(); print('status page: widths, pictures, text ok')
asyncio.run(main())
