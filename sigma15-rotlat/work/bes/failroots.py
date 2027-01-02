#!/usr/bin/env python3
"""failroots.py: RUN/hard.txt -> RUN/failroots.txt, one line per refused hard root (newest run of each cell): cell z0 z1 root | rule gap boxes"""
import re,os,json
R=os.path.dirname(os.path.dirname(os.path.realpath(__file__)))+'/pairs/'; D={}; n=None
Z={c['name']:c for c in json.load(open(R+'cfg.json'))['cells']}
for l in open(R+'hard.txt'):
    if not l.startswith(' '): n=l.split()[0]; D[n]=[]; continue
    m=re.match(r'  ROOT (\d+ \d+ \d+) .*refused (\S+) .*gap (\S+) root gap .*boxes (\d+)',l)
    if m and n in Z: D[n].append(m.groups())
with open(R+'failroots.txt','w') as f:
    for n in sorted(D,key=lambda n:(n[0],int(n[1:]))):
        for r,k,g,b in D[n]: f.write('%s %.7f %.7f (%s) | %s gap %.3f boxes %s%s\n'%(n,Z[n]['z0']/2**28,Z[n]['z1']/2**28,r.replace(' ',','),k,float(g),b,' CAP' if int(b)>=200000 else ''))
print({n:len(D[n]) for n in D if D[n]})
