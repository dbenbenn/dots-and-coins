"""mk14.py DIR : DIR/T.pt = g12/KEEP-T.pt + samples 3 to 5 (later rows win) + a pattern from sample 4: small-angle peaks where BOTH distances lie next to the same touching distance (narrow cells 1e-7 wide: full, their neighbors less; broad at 2, only steps 0 to 15 elsewhere), until Lean's rows replace it"""
import sys,os,shutil; sys.path.insert(0,'box/tab'); import torch,numpy as np
from leanT import apply
T=torch.load('box/tab/g12/KEEP-T.pt',weights_only=False); ns=np.asarray(T['NS'],float); K=len(ns)-1; w=ns[1:]-ns[:-1]; nar=np.where(w<1e-6)[0]; SX,SM=T['SX'].numpy(),T['SM'].numpy(); T['Z']=T['Z'].float()
P=torch.zeros(1024); a=0
for b,v in ((4,2.6),(8,2.2),(16,1.8),(32,1.6),(64,1.1),(128,.4),(1024,.15)): P[a:b]=v; a=b
Q=torch.zeros(1024); a=0
for b,v in ((2,.6),(8,1.6),(16,.9),(32,.5),(128,.2)): Q[a:b]=v; a=b          # touching distances other than 2 (sample 5)
D=sys.argv[1]; n=0; done=set()
for c in nar:
    two=c in (70,71)
    for i in range(max(0,c-3),min(K,c+7)):
        for j in range(max(0,c-3),i+1):
            near=i in nar and j in nar
            if (i,j) in done or ns[i]-ns[c]>(.035 if two else .012) or ns[c]-ns[j]>(.035 if two else .012): continue
            done.add((i,j)); x=P*(1 if near else .4) if two else Q*(1.6 if ns[c]>3.99 and ns[c]<4.01 else 1 if near else .5); s,m=int(SX[i,j]),int(SM[i,j]); T['Z'][i,j]+=x; n+=1
            if i!=j: T['Z'][j,i]+=x
            if m>1: T['SZ'][s:s+m*m]+=x
print('cells with the pattern',n); apply(T,['lean/native/store/cols/sample3.npz','lean/native/store/cols/sample4.npz','lean/native/store/cols/sample5.npz'],True)
os.makedirs(D+'',exist_ok=True); torch.save(T,D+'/T.pt'); shutil.copy('box/tab/g12/T.pt.side.npz',D+'/T.pt.side.npz')
