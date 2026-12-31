import re,sys,collections
W=65536*262144; C=collections.defaultdict(lambda:[0,0.,0.,0.]); L=[]
for x in open(sys.argv[1]):
    if 'hint none' not in x: continue
    w=int(x.split()[1])/W
    for d,k,k2,c,a in re.findall(r'(\d+,\d+):k(\d)>(\d) cost ([\d.]+) arc ([\d.]+)',x):
        q=C[d,k,k2]; q[0]+=1; q[1]+=w; q[2]+=w*float(c); q[3]+=w*float(a); L.append((w*min(float(c),1e6),w,d,k,k2,c,a,x.strip()[:260]))
for k,q in sorted(C.items(),key=lambda z:-z[1][2]): print(k,'leaves %d weight %.5f cost %.3f arc %.3f'%tuple(q))
for l in sorted(L,reverse=True)[:int(sys.argv[2])]: print(*l)
