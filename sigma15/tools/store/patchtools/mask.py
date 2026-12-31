"""mask.py IN.npz OUT.npz PLAN.json.. : rows of the cells that these plans compute again are left out"""
import sys,json,numpy as np
a,b,*P=sys.argv[1:]; d=np.load(a,allow_pickle=True); C={tuple(c) for p in P for f in json.load(open(p))['files'] for c in f['cells']}
ij=d['ij']; k=np.unique([i*4096+j for i,j in C]); w=~np.isin(ij[:,0].astype(np.int64)*4096+ij[:,1],k)
np.savez(b,**{x:d[x][w] if len(d[x])==len(ij) else d[x] for x in d.files}); print('rows',len(ij),'->',int(w.sum()))
