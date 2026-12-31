exec(open('/tmp/sigma15-native/cost1.py').read().split("for f in p['files']")[0])
print(Y[:8], [sp(c,e) for c,e in ((0,0),(1,0),(1,1),(2,0))]); import json
f=[f for f in p['files'] if f['name']=='A03_0'][0]; print(f, 'corner',[g for g in p['files'] if g['name']=='corner'][0])
print({s:(v['grid'],v['kn'],v['k'],v['U'],v['oX']) for s,v in p['sets'].items() if s[0]=='A'}); print(P.STRIP.keys() if hasattr(P,'STRIP') else '', [ (k,len(v)) for k,v in P.STRIP.items()])
for h in ('a0','1.25e-5','6.25e-6'):
    for cells in ([(0,0)],[(1,0)],[(0,0),(1,0),(1,1)]):
        try: 
            hh=h if h=='a0' else float(h); print(h,cells,cost('A03',hh,hh,cells))
        except Exception as e: print(h,cells,repr(e)[:100])
