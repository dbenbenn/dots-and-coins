"""test of leanT.py on a small invented table: every row lands where the training looks it up"""
import sys; sys.path.insert(0,'box/tab'); import numpy as np,torch,tempfile,os; from leanT import apply
K=5; rg=np.random.default_rng(1); SM=np.ones((K+1,K+1),int); SX=-np.ones((K+1,K+1),int); n=0
for i in range(K):
    for j in range(i+1):
        if (i+j)%2==0: SM[i,j]=SM[j,i]=2+2*(i==j); SX[i,j]=SX[j,i]=n; n+=SM[i,j]**2
T=dict(Z=torch.zeros(K+1,K+1,1024),SZ=torch.zeros(n,1024),SX=torch.tensor(SX),SM=torch.tensor(SM),NS=np.arange(K+1.)); R=[]; V={}
for i in range(K):
    for j in range(i+1):
        m=SM[i,j]
        for p in range(m*m):
            a,b=divmod(p,m)
            if i==j and a<b: continue
            V[i,j,p]=rg.normal(size=1024).astype(np.float32); R.append((i,j,m,p))
t=tempfile.mkdtemp(); f=t+'/a.npz'; g=t+'/b.npz'; h=len(R)//2
sv=lambda f,R:np.savez(f,ij=np.array([r[:2] for r in R]),m=np.array([r[2] for r in R]),part=np.array([r[3] for r in R]),z=np.array([V[r[0],r[1],r[3]] for r in R])); sv(f,R[:h]); sv(g,R[h:])
O=apply(dict(T),[f,g])
for i,j,m,p in R:
    v=V[i,j,p]; a,b=divmod(p,m); s=SX[i,j]; x=[O['Z'][i,j],O['Z'][j,i]] if m==1 else [O['SZ'][s+p]]+([O['SZ'][s+b*m+a]] if i==j else [])
    for y in x: y=y.numpy(); assert (y>=v).all() and np.abs(y-v).max()<1e-6
H=apply(dict(T),[f]); assert all((H['Z'][i,j]==0).all() if m==1 else (H['SZ'][SX[i,j]+p]==0).all() for i,j,m,p in R[h:]); bad=0
o=next(r for r in R if r[1]>0); q=next(r for r in R if r[1]==0 and r[2]==1); W=[r for r in R if r[1]==0 and r[3]%r[2]==0 and r[2]>1]
for r in (R+[o],R+[next(r for r in W if r[0]>0)]*2,R+[(0,0,SM[0,0],0)]*3,R+[q]*2,[(1,3,1,0)],[(0,0,2,0)]):
    try: V.setdefault((1,3,0),V[0,0,0]); sv(g,r); apply(dict(T),[g])
    except AssertionError: bad+=1
sv(g,[(0,0,SM[0,0],0)]*3); apply(dict(T),[g])          # the corner: three rows are fine
X=dict(V)          # the strip s <= .001: a second row for part b = 0 of a cell (c,0); the larger of both, in both orders
for r in W+[q]:
    for up in (1,-1):
        i,j,m,p=r; w=(V[r[0],r[1],r[3]]+up*np.sign(np.arange(1024)-500)).astype(np.float32); np.savez(g,ij=np.array([(i,j)]*2),m=np.array([m]*2),part=np.array([p]*2),z=np.array([V[i,j,p],w])); O=apply(dict(T),[g]); a,b=divmod(p,m); s=SX[i,j]
        for y in ([O['Z'][i,j],O['Z'][j,i]] if m==1 else [O['SZ'][s+p],O['SZ'][s+b*m+a] if i==j else O['SZ'][s+p]]): assert np.abs(y.numpy()-np.maximum(V[i,j,p],w)).max()<1e-6
print('ok' if bad==6 else 'bad input accepted: %d'%(6-bad))
