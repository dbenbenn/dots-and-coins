import json,numpy as np
exec(open('/tmp/sigma15-native/cost1.py').read().split("for f in p['files']")[0])
W=np.diff(Y); thin=[c for c in range(60,200) if W[c]<=2e-6]; print([(c,round(Y[c],7),float('%.2g'%W[c])) for c in thin])
last={}
for f in p['files']:
    for c in f['cells']: 
        if tuple(c) not in last or (f.get('patch') or 0)>=last[tuple(c)][0]: last[tuple(c)]=(int(f.get('patch') or 0),f['name'],f['set'],f['h'],f['hy'])
for a in thin:
    for b in thin:
        if b<=a and (a,b) in last: print((a,b),last[a,b],end='; ')
print(); print({s:(v['grid'],v['kn'],v['k'],v['U'],v['oX'],v['oY']) for s,v in p['sets'].items() if s[:2] in('BB',)})
