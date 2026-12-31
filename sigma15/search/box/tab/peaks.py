"""peaks.py T.pt FILE.npz : Lean's rows minus the raises of T by groups of angle steps (largest per group)"""
import sys; import numpy as np,torch
T=torch.load(sys.argv[1],mmap=True,weights_only=False); ns=np.asarray(T['NS'],float); d=np.load(sys.argv[2]); g=(0,2,4,8,16,32,64,128,1024); print('steps from',g[:-1])
for k,(i,j) in enumerate(d['ij'].tolist()):
    b=(T['SZ'][int(T['SX'][i,j])+int(d['part'][k])] if d['m'][k]>1 else T['Z'][i,j]).numpy(); e=d['z'][k]-b; print((i,j),'%.5g %.5g'%(ns[i],ns[j]),'part',d['part'][k],'mean %+.2f |'%e.mean(),' '.join('%+.2f'%e[a:b].max() for a,b in zip(g,g[1:])),'| value',' '.join('%.1f'%d['z'][k][a:b].max() for a,b in zip(g,g[1:])))
