import sys,json,numpy as np; sys.path.insert(0,'lean/native/store'); import onepass as O
D='/tmp/sigma15-native/fin'; p=json.load(open(D+'/plan.json')); p['files']+=[dict(name='corner3')]
A=[4,12,20,23,24,26,32,40,64,96,108,138,144,200,260,341,500,760,860,890,1000]; print('ang',A)
for f in p['files']:
    if f['name'] not in('A03_0','corner','corner3'): continue
    k=O.keys(D,f) if not f['name'].startswith('corner') else np.fromfile(D+'/row/%s.key'%f['name']+'',np.uint16).reshape(-1,4); q=np.memmap(D+'/row/%s.row'%f['name'],np.uint8,'r').reshape(-1,1092); print(f['name'],len(k),k[:3].tolist())
    for n in range(len(k)):
        if (f['name'].startswith('corner') and n<6) or (k[n][0]==0 and k[n][1]==0 and tuple(k[n][2:]) in((0,0),(1,0))) or (k[n][0]==0 and k[n][1]>5): v=(2*O.dec(np.array(q[n:n+1]))/65536-4)[0]; print(f['name'],k[n].tolist(),v[A].round(2))
