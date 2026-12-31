import sys; sys.path[:0]=['box/tab']; import torch,numpy as np
d=torch.load('box/tab/g3/T.pt',weights_only=False,mmap=True); NS=d['NS']; print({k:(tuple(v.shape) if hasattr(v,'shape') else v) for k,v in d.items()})
Z=d['Z'][:-1,:-1]; K=len(NS)-1; il=np.tril_indices(K); z=Z[il[0],il[1]]; print('unsplit raises',z.shape,z.min(),z.max(),z.mean())
nod=lambda z:torch.cat([z[:,:1],torch.maximum(z[:,1:],z[:,:-1]),z[:,-1:]],1)
n=nod(z); m=(n[:,1:]+n[:,:-1])/2-z; print('nodal (max of neighbors), linear, minus step raise: mean %.4f; by quantiles of pairs mean'%m.mean(),torch.quantile(m.mean(1),torch.tensor([.5,.9,.99,1.])),'max',m.max())
for q in (2,4,8,16):
    w=z.reshape(len(z),1024//q,q).amax(-1); print('step raise on',1024//q,'bins: mean loss %.4f'%(w.mean()-z.mean()), ' nodal at that step %.4f'%(((lambda n:(n[:,1:]+n[:,:-1])/2)(nod(w))).mean()-z.mean()))
sm=d['SM'][:-1,:-1][il]; print('parts',{int(a):int((sm==a).sum()) for a in sm.unique()}); print('SZ',d['SZ'].shape,d['TT'].min(),d['TT'].max(),d['SZ'].max())
