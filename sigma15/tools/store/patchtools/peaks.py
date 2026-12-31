import numpy as np,torch,collections
T=torch.load('box/tab/g16/KEEP-T.pt',weights_only=False,mmap=True); d=np.load('lean/native/store/cols/final.npz'); ij,m,p,S,z=d['ij'],d['m'],d['part'],d['set'],d['z']
SX,SZ,Z=T['SX'].numpy(),T['SZ'],T['Z']; N=len(ij); mx=np.zeros(N); mn=np.zeros(N)
b=20000
for k in range(0,N,b):
    s=slice(k,k+b); i,j=ij[s].T; mm=m[s]; o=np.zeros((len(i),1024),np.float32); w=mm>1; o[w]=SZ[torch.tensor(SX[i[w],j[w]].astype(np.int64)+p[s][w])][:,:1024].float().numpy(); o[~w]=Z[torch.tensor(i[~w].astype(np.int64)),torch.tensor(j[~w].astype(np.int64))][:,:1024].float().numpy(); e=z[s]-o; mx[k:k+b]=e.max(1); mn[k:k+b]=e.mean(1)
np.savez('/tmp/sigma15-native/peaks.npz',mx=mx,mn=mn)
C=collections.defaultdict(lambda:[-9,-9,''])
for (a,b_),x,y,s in zip(ij.tolist(),mx,mn,S): c=C[a,b_]; c[0]=max(c[0],x); c[1]=max(c[1],y); c[2]=s
import json; json.dump([[int(a),int(b),float(c[0]),float(c[1]),str(c[2])] for (a,b),c in C.items()],open("/tmp/sigma15-native/peaks.json","w"))
for t in (.4,.6,.8,1,1.5,2,3):
    k=[c for c in C if C[c][0]>t]; print('peak >',t,':',len(k),'cells of',len(C),'distances r',len({a for a,_ in k}),'s',len({b for _,b in k}),collections.Counter(C[c][2] for c in k).most_common(12))
