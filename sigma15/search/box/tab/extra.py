"""extra.py T.pt OUT.pt "CLASS X [Y], ..." : T with every raise higher by X + Y r (r = larger distance) for the classes named (grid.cls): what loss of Lean's pair bound can a certificate bear?"""
import sys,os,shutil; a_=sys.argv[:]; sys.argv=a_[:1]; import numpy as np,torch; exec([l for l in open('box/tab/grid.py') if l.startswith('def cls')][0])          # without the libraries of grid.py
d=torch.load(a_[1],weights_only=False); E={t.split()[0]:[float(x) for x in (t.split()[1:]+['0'])[:2]] for t in a_[3].split(',')}; NS=np.asarray(d['NS'],float); K=len(NS)-1; n=d['Z'].shape[0]
X=torch.zeros(n,n)
for i in range(K):
    for j in range(i+1): e=E.get(cls(NS[i],NS[j]),(0,0)); X[i,j]=X[j,i]=e[0]+e[1]*NS[i]
d['Z']=(d['Z'].float()+X[:,:,None]).float(); SX,SM,SZ=d['SX'],d['SM'],d['SZ'].float(); c=0
for i,j in (SX>=0).nonzero().tolist():
    if i>=j and SM[i,j]>1: m=int(SM[i,j]); s=int(SX[i,j]); SZ[s:s+m*m]+=X[i,j]; c+=m*m
d['SZ']=SZ; torch.save(d,a_[2]); shutil.copy(a_[1]+'.side.npz',a_[2]+'.side.npz'); print('parts raised',c,'of',len(SZ),'cells',int((X>0).sum()))
