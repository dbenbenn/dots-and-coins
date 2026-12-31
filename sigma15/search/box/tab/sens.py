"""sens.py T CERT.pt HARD.npz "CLASS X, ..." TSOFT : which classes hold the level up: weights exp(Phi/TSOFT) on the hard set, Phi against T + X by class; weight of a class = rise of the level per unit of extra loss there"""
import sys,os,collections; ar=sys.argv[:]; import numpy as np,torch; q={}; sys.argv=['x',ar[1],ar[2],'0','x']; os.environ['NODES']='old'; os.environ['SLOSS']='.5'; exec(open('box/train2.py').read().split("NP=int(")[0],q); torch.set_num_threads(3); exec([l for l in open('box/tab/grid.py') if l.startswith('def cls')][0])
E={t.split()[0]:float(t.split()[1]) for t in ar[4].split(',')} if ar[4] else {}; NS=np.asarray(q['NS'],float); n=len(NS)-1; N=['A0','AA','BA','CA','BB','CB','CC','DC','DD','DE']; M=np.zeros((n,n),int)
for i in range(n):
    for j in range(i+1): M[i,j]=M[j,i]=N.index(cls(NS[i],NS[j]))
X=np.array([E.get(c,0) for c in N]); C=torch.tensor(np.load(ar[3])['C']).clamp(1e-6,56); C=C[q['ok'](C)]
with torch.no_grad(): Q=q['L']*q['mask'][:,:,None]; W=Q@Q.transpose(1,2); v=torch.cat([q['ker'](x,W)+q['lin'](x) for x in C.split(4000)]).numpy().astype(float)
S=C.numpy(); ix=np.clip(np.searchsorted(NS,S,'right')-1,0,n-1); K=np.stack([M[ix[:,(k+1)%3],ix[:,(k+2)%3]] for k in range(3)],1); v=v+X[K].sum(1); w=np.exp((v-v.max())/float(ar[5])); m=(np.sort(v)[-1500]); w=np.exp(np.minimum(v-m,0)/float(ar[5])); w/=w.sum(); print('level (1500th) %.3f'%m)
c=np.array([(w[:,None]*(K==k)).sum() for k in range(len(N))])
for k in np.argsort(-c*np.maximum(X,.01)): print('%s weight %.3f extra %.2f product %.3f'%(N[k],c[k],X[k],c[k]*X[k]))
