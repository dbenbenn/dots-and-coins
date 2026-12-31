"""blk.py T.pt FILES : Lean's raises minus those of T by set and block (each T cell counts once): mean, standard error, worst blocks; and the mean by groups of angle steps"""
import sys; import numpy as np,torch
T=torch.load(sys.argv[1],weights_only=False,mmap=True); NS=np.asarray(T['NS']); D=[np.load(f) for f in sys.argv[2:]]; C=lambda k:np.concatenate([d[k] for d in D]); ij,m,p,z,B,S=[C(k) for k in ('ij','m','part','z','block','set')]; F=np.concatenate([np.full(len(d['ij']),i) for i,d in enumerate(D)])
e=np.array([z[k]-(T['SZ'][int(T['SX'][i,j])+p[k]] if m[k]>1 else T['Z'][i,j]).float().numpy() for k,(i,j) in enumerate(ij)]); a=e.mean(1); b=[0,2,8,32,128,512,896,1008,1024]
for c in sorted(set(S)):
    M={}; A=[]
    for g in sorted({(F[k],B[k]) for k in np.where(S==c)[0]}):
        w=np.where((S==c)&(F==g[0])&(B==g[1]))[0]; q,inv=np.unique(ij[w],axis=0,return_inverse=True); inv=inv.ravel(); cm=np.array([e[w[inv==u]].mean(0) for u in range(len(q))]); M[g]=(cm.mean(),NS[q[:,0].min()],NS[q[:,0].max()+1],NS[q[:,1].min()],NS[q[:,1].max()+1]); A.append(cm.mean(0))
    v=np.array([x[0] for x in M.values()]); A=np.mean(A,0); print('%-5s %5d rows %3d blocks: %+.3f +- %.3f | steps'%(c,(S==c).sum(),len(v),v.mean(),v.std(ddof=1)/len(v)**.5 if len(v)>1 else 0),b,' '.join('%.2f'%A[x:y].mean() for x,y in zip(b,b[1:])),'| max angle %.1f | worst:'%e[S==c].max(),'; '.join('%+.2f r %.3g-%.3g s %.3g-%.3g'%M[g] for g in sorted(M,key=lambda g:-M[g][0])[:3]))
