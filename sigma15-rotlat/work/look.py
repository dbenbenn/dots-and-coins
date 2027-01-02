import torch,numpy as np
d=torch.load('box/tab/cert-o31.pt',weights_only=False,map_location='cpu'); print({k:(v.shape if hasattr(v,'shape') else v) for k,v in d.items()})
print(d['nodes'][-12:])
T=torch.load('box/tab/g41/T.pt',weights_only=False,mmap=True); print({k:(v.shape,v.dtype) for k,v in T.items()}); print(T['NS'][-10:])
z=np.load('box/tab/g41/T.pt.side.npz'); print({k:z[k].shape for k in z}); print(z['c']); print(z['g'][-8:],z['s'][-8:])
print(T['q'].shape); np.set_printoptions(linewidth=200,precision=5,suppress=True); print(T['q'][:])
