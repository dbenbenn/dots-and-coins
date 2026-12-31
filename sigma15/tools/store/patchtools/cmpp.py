# patch rows against the old rows and the table, where the old row exceeds it
import sys,numpy as np,torch; sys.path[:0]=['lean/native/store','box/tab']; import onepass as O
D='/tmp/sigma15-native/fin/'; P,olds=sys.argv[1],sys.argv[2:]; T=torch.load('box/tab/g16/KEEP-T.pt',weights_only=False,mmap=True); g=lambda n:(np.fromfile(D+'row/'+n+'.key',np.uint16).reshape(-1,4).astype(np.int64),np.fromfile(D+'row/'+n+'.row',np.uint8).reshape(-1,1092))
kb,qb=g(P); ib=O.kid(kb); A=[];B=[];C=[]
for o in olds:
    ka,qa=g(o); w=np.isin(O.kid(ka),ib); ka,qa=ka[w],qa[w]; ix={int(x):i for i,x in enumerate(ib)}
    if len(ka): A.append(2*O.dec(qa)/65536-4); j=np.array([ix[int(x)] for x in O.kid(ka)]); B.append(2*O.dec(qb[j])/65536-4); C+=[(T['SZ'][int(T['SX'][c,e])+a*int(T['SM'][c,e])+b] if T['SM'][c,e]>1 else T['Z'][c,e]).float().numpy()[:1024] for c,e,a,b in ka]
A,B,C=np.concatenate(A),np.concatenate(B),np.stack(C); e=A-C; d=B-A
print(len(kb),'rows,',len(A),'compared; mean change %.3f; new minus table mean %.3f'%(d.mean(),(B-C).mean()))
for lo,hi in ((-9,.1),(.1,.3),(.3,.6),(.6,1),(1,9)): m=(e>=lo)&(e<hi); print('old minus table in %.1f..%.1f: %d angles, change %.3f, left %.3f'%(lo,hi,m.sum(),d[m].mean() if m.any() else 0,(B-C)[m].mean() if m.any() else 0))
