"""tests of triangles.html (run by publish.sh)"""
import asyncio, pathlib, os, subprocess
if 'PLAYWRIGHT_BROWSERS_PATH' not in os.environ:
    try: os.environ.update(l.split('=', 1) for l in subprocess.run(['systemctl', '--user', 'show-environment'], capture_output=True, text=True).stdout.splitlines() if l.startswith('PLAYWRIGHT'))
    except OSError: pass
from playwright.async_api import async_playwright
URL = pathlib.Path(__file__).with_name('triangles.html').resolve().as_uri()
async def main():
    async with async_playwright() as p:
        b = await p.chromium.launch(); errs = []; g = await b.new_page(viewport=dict(width=1100, height=900)); g.on('pageerror', lambda e: errs.append(str(e))); await g.goto(URL); await g.wait_for_timeout(600)
        v = lambda *i: g.evaluate("i=>i.map(k=>+document.getElementById(k).value.replace('−','-'))", list(i))
        # values from separate numpy code with the exact tables: [distances, even split, with the squares]
        for r, a, c in (([2.0001]*3, 13.27, -.66), ([2, 2, 3.4642], 4.97, -.44), ([.28, 2, 2], 8.43, -.56), ([1, 1, 1], -9.39, -5.38), ([4, 4, 4], -10.66, -5.61), ([20, 20, 20], -5.00, -2.90)):
            x = await g.evaluate('r=>value(...r.map(side))', r); print(r, x, 'expected', a, c); assert abs(x[0]-a) < .12 and abs(x[1]-c) < .15
        # no triangle is above zero with the squares: random triangles, many near distance 2 and near 0
        m = await g.evaluate("""()=>{let m=-9,w,n=0;const f=()=>{const u=Math.random();return u<.3?2+.06*(Math.random()-.5):u<.5?.5*Math.random():u<.9?9*Math.random():50*Math.random()};while(n<150000){const r=[f(),f(),f()].sort((a,b)=>a-b);if(r[0]<.002||r[2]>r[0]+r[1])continue;n++;const v=value(...r.map(side))[1];if(v>m){m=v;w=r}}return[m,w]}"""); print('highest of 150000', m); assert m[0] < 0
        for s in ('honey', 'twins', 'grid', 'rand'):
            await g.click(f'[data-set={s}]'); await g.wait_for_timeout(80); x = await v('n0', 'n1', 'm0', 'm1', 's0', 's1'); print(s, x); assert x[1] == 0 and x[3] < 0 and x[4] <= x[5] < 0
            # the sum of all triangles equals the sum over pairs and centers, and the squares, computed from the points, are not negative
            q = await g.evaluate("""()=>{let t=14*CC;for(let k=0;k<14;k++){const X=new Float64Array(NV),Y=new Float64Array(NV);for(let j=0;j<14;j++)if(j!=k){const x=P[j][0]-P[k][0],y=P[j][1]-P[k][1],a=Math.atan2(y,x),z=side(Math.hypot(x,y));for(let i=0;i<NV;i++){X[i]+=z.v[i]*Math.cos(MODE[i]*a);Y[i]+=z.v[i]*Math.sin(MODE[i]*a);if(i<K0)t+=2*U[i*ROW]*z.v[i]}}for(let i=0;i<NV;i++)t+=X[i]**2+Y[i]**2}return t}"""); print('squares', q); assert q > 0 and abs(q-(x[5]-x[4])) < 2
        A = await g.locator('#p').bounding_box(); await g.locator('#p').scroll_into_view_if_needed(); await g.click('[data-set=grid]'); await g.wait_for_timeout(80); A = await g.locator('#p').bounding_box(); u = A['width']/10.4; q = await g.evaluate('P[5]')
        X = lambda x, y: (A['x']+A['width']/2+u*x, A['y']+A['height']/2-u*y); await g.mouse.move(*X(*q)); await g.mouse.down(); await g.mouse.move(*X(q[0]+.4, q[1]-.3), steps=4); await g.mouse.up(); z = await g.evaluate('P[5]'); assert abs(z[0]-q[0]-.4) < .03 and abs(z[1]-q[1]+.3) < .03, (q, z)
        for n in range(3): await g.click('#more')
        await g.click('#sixty'); await g.wait_for_timeout(80); x = await v('q0', 'q1', 'q2'); print('six arrows', x); assert x == [6, -6, 0]
        for s in ('2', '0.28'):
            await g.click(f'[data-s="{s}"]'); await g.wait_for_timeout(300)
            o = await g.evaluate("['t0','t1'].map(i=>{const e=document.getElementById(i),d=e.getContext('2d').getImageData(0,0,e.width,e.height).data;let n=0;for(let k=0;k<d.length;k+=4)if(d[k]>d[k+2]+30)n++;return n})"); print('orange pixels, s =', s, o); assert o[0] > 0 and o[1] == 0
        assert not errs, errs
        for w in (390, 320):
            m = await b.new_page(viewport=dict(width=w, height=844), color_scheme='dark'); m.on('pageerror', lambda e: errs.append(str(e))); await m.goto(URL); await m.wait_for_timeout(400); x = await m.evaluate('document.documentElement.scrollWidth'); print('phone width', x); assert x <= w
        assert not errs, errs; await b.close()
asyncio.run(main())
