import sys,os; os.environ.setdefault('CACHE','/tmp/sigma15-native/pr2cache'); sys.path[:0]=['box/tab']
import numpy as np; from grid import *
d='box/tab/g3'; NS=np.load(d+'/NS.npy'); lev=np.maximum(np.load(d+'/lev.npy'),0); g=Grid(NS); K=g.K; R={}
for i in range(K):
    for j in range(i+1):
        l=int(lev[i,j]); u=setting(NS[i],NS[j],l); f,na,nu,ns=u[:4]; mo=u[6]; h=u[9] if len(u)>9 else f
        R.setdefault((f,na,nu,ns,mo),set()).add(i); R.setdefault((h,na,nu,ns,mo),set()).add(j)
bk=[0,.012,.05,.3,1,2,4,9.5,20,60]
T=np.zeros(9)
for q in sorted(R,key=str):
    c=g.count(q[0]); v=[sum(c[a] for a in R[q] if bk[k]<=NS[a]<bk[k+1]) for k in range(9)]; T+=v; print(q,v)
print('all',T,T.sum())
X=g.cells(1)[0]; 
for r in (0,.001,.003,.01,.03,.1,.2,.5,1,2,3,5,10,20,30): 
    m=np.searchsorted(X[:,0],r); print(r,X[min(m,len(X)-1)], X[min(m,len(X)-1)][1]-X[min(m,len(X)-1)][0],end='; ')
