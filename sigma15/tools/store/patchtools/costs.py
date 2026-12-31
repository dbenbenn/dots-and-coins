import json,sys
exec(open('/tmp/sigma15-native/cost1.py').read().split("for f in p['files']")[0])
L=json.load(open('/tmp/sigma15-native/list10.json'))
for g in ('DE2','DC4','CA2','DD4','DC3'):
    A=sorted((x[0],x[1]) for x in L if x[5]==g)
    fam=[s for s in p['sets'] if s[:2]==g[:2]]
    for s in sorted(fam):
        for h,hy in (('0.25','0.25'),('0.25','0.125'),('0.25','0.0625'),('0.5','0.0625'),('0.125','0.0625')):
            try: x=cost(s,h,hy,A); print(g,len(A),s,h,hy,'hours %.2f gb %.1f'%(x['hours']+x['usex'],min(x['keptx'],x['kepty'])))
            except Exception as e: print(g,s,h,hy,repr(e)[:80])
