"""tests of shortfall.html (run by publish.sh)"""
import asyncio, pathlib, math, os, subprocess
if 'PLAYWRIGHT_BROWSERS_PATH' not in os.environ:
    try: os.environ.update(l.split('=', 1) for l in subprocess.run(['systemctl', '--user', 'show-environment'], capture_output=True, text=True).stdout.splitlines() if l.startswith('PLAYWRIGHT'))
    except OSError: pass
from playwright.async_api import async_playwright
URL = pathlib.Path(__file__).with_name('shortfall.html').resolve().as_uri()
async def main():
    async with async_playwright() as p:
        b = await p.chromium.launch(); errs = []
        pg = await b.new_page(viewport={'width': 1180, 'height': 1150}); pg.on('pageerror', lambda e: errs.append(str(e))); await pg.goto(URL); await pg.wait_for_timeout(500); await pg.screenshot(path='/tmp/s1.png')
        v = lambda: pg.evaluate("['k','km','b','e','em'].map(i=>+document.getElementById('v-'+i).value)")
        print('paper example', await v(), 'sides of W:', await pg.evaluate('poly(...pos()).length'))
        async def at(r, t, c): await pg.evaluate(f'r={r};t={t};c={c};draw()'); return await v()
        for c, b13 in ((.0162, 18.808), (.02, 31.563)): x = await at(1, 0, c); assert abs(x[2] - b13) < .06, x
        # known means (paper, fig/data.py): c = 1/50, in units of the budget
        for r, k, e in ((2.0001, 1.387, 4.96), (.1, 1.121, 20.45), (.2, .813, 10.64), (1., .364, 2.556)):
            x = await at(r, 13, .02); print('r', r, 'means / budget', round(x[1]/31.563, 3), round(x[4]/31.563, 3), 'expected', k, e); assert abs(x[1]/31.563 - k) < .03 and abs(x[4]/31.563 - e) < .05
        # shortfall region + excess against a pixel count of the definitions
        x = await at(1.15, 27, .0778)
        px = await pg.evaluate("""()=>{const[X,Y]=pos(),C=LAT.map(l=>[X+l[0],Y+l[1]]),n=1500;let k=0,e=0;for(let i=0;i<n;i++)for(let j=0;j<n;j++){const a=(i+.5)/n*2.4-1.2,b=(j+.5)/n*2.4-1.2,m=Math.hypot(a,b);if(m<1||Math.abs(a)>1||Math.abs(a/2+b*S3/2)>1||Math.abs(-a/2+b*S3/2)>1)continue;const W=C.every(q=>m<Math.hypot(a-q[0],b-q[1])),co=m*m<=1+2*c;if(W&&!co)e++;if(!W&&co&&C.every(q=>1<=Math.hypot(a/m-q[0],b/m-q[1])))k++}return[k,e].map(v=>v*(2.4/n)**2*1e4)}""")
        print('formula', x[0], x[3], 'pixel count', px); assert abs(px[0] - x[0]) < 1.5 and abs(px[1] - x[3]) < 1.5
        A = await pg.locator('#p').bounding_box(); u = A['width']/4.24; P = lambda x, y: (A['x'] + A['width']/2 + u*x, A['y'] + A['height']/2 - u*y)
        await pg.click('[data-ex=far]'); a = await pg.evaluate('pos()'); await pg.mouse.move(*P(-1, -1)); await pg.mouse.down(); await pg.mouse.move(*P(-.7, -1.2), steps=5); await pg.mouse.up(); d = await pg.evaluate('pos()'); d = [round(q - w, 2) for q, w in zip(d, a)]; print('drag by (.3,-.2):', d); assert d == [.3, -.2]
        # dragging in the graphs turns x: 1/4 of the plot is 15 degrees in the curves, 90 in the unrolled ring
        for i, m, full in (('k', 44, 60), ('e', 44, 60), ('u', 0, 360)):
            await pg.evaluate('r=1.15;t=350;draw()'); g = await pg.locator('#' + i).bounding_box(); x, y = g['x'] + 100, g['y'] + g['height']/2
            await pg.mouse.move(x, y); await pg.mouse.down(); await pg.mouse.move(x + (g['width'] - m)/4, y, steps=4); await pg.mouse.up(); T = await pg.evaluate('[r,t]'); print('drag in', i, T); assert abs(T[0] - 1.15) < 1e-9 and abs(T[1] - (350 + full/4) % 360) < .5
        # the dot lies on the drawn curves
        for rr, cc in ((1.15, .0778), (1.15, .02), (2.003, .02), (1, .02), (.1, .02), (1.8, .05)):
            o = await pg.evaluate("([a,b])=>{r=a;c=b;t=0;draw();const f=(A,q)=>{let i=1;while(i<A.length-1&&A[i][0]<q)i++;const[u,v]=[A[i-1],A[i]],w=v[0]>u[0]?(q-u[0])/(v[0]-u[0]):0;return u[1]+w*(v[1]-u[1])};let m=[0,0];for(let q=.02;q<60;q+=.037){const z=areas(r*Math.cos(q*Math.PI/180),r*Math.sin(q*Math.PI/180),FINE);m=[Math.max(m[0],Math.abs(z[0]-f(sweep.a,q))),Math.max(m[1],Math.abs(z[1]-f(sweep.b,q)))]}return[...m,Math.max(...sweep.a.map(v=>v[1])),Math.max(...sweep.b.map(v=>v[1]))]}", [rr, cc])
            print('dot off the curve, r', rr, 'c', cc, [round(q, 2) for q in o]); assert o[0] < .03*o[2] + 1 and o[1] < .03*o[3] + 1
        for k in ('two', 'near', 'paper'): await pg.click(f'[data-ex={k}]'); await pg.wait_for_timeout(80); print(k, await v())
        await pg.click('[data-ex=two]'); await pg.wait_for_timeout(100); await pg.screenshot(path='/tmp/s2.png')
        print('ms per move', await pg.evaluate("()=>{const s=performance.now();for(let i=0;i<10;i++){r=1+i*.01;draw()}return (performance.now()-s)/10}"))
        m = await b.new_page(viewport={'width': 390, 'height': 844}, color_scheme='dark'); m.on('pageerror', lambda e: errs.append(str(e))); await m.goto(URL); await m.wait_for_timeout(500); await m.screenshot(path='/tmp/s3.png', full_page=True); w = await m.evaluate('document.documentElement.scrollWidth'); print('phone width', w); assert w <= 390
        print('errors', errs); assert not errs; await b.close()
asyncio.run(main())
