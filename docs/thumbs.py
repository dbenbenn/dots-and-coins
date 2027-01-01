"""img/*.png: the pictures on index.html, taken from the first canvas (triangles: #t0) of each page in light and dark; thumbs.py [PAGE...]"""
import asyncio, pathlib, sys
from playwright.async_api import async_playwright
D = pathlib.Path(__file__).resolve().parent; (D/'img').mkdir(exist_ok=True)
async def main():
    async with async_playwright() as p:
        b = await p.chromium.launch()
        for dark in (0, 1):
            c = await b.new_context(viewport=dict(width=700, height=900), color_scheme='dark' if dark else 'light', reduced_motion='reduce')
            for f in sys.argv[1:] or ('disjoint', 'turned', 'exact', 'shifts', 'shortfall', 'triangles', 'forty', 'fifteen', 'sixteen'):
                g = await c.new_page(); await g.goto((D/(f+'.html')).as_uri()); await g.wait_for_timeout(700)
                e = g.locator('#t0' if f == 'triangles' else 'canvas').first; await e.scroll_into_view_if_needed(); x = await e.bounding_box(); w = min(x['width'], x['height']*1.5); h = w/1.5
                await g.screenshot(path=D/'img'/f'{f}{"-dark"*dark}.png', clip=dict(x=x['x']+(x['width']-w)/2, y=x['y']+(x['height']-h)/2, width=w, height=h)); await g.close()
        await b.close()
asyncio.run(main())
