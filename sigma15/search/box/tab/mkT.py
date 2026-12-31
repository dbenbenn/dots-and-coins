"""mkT.py U.pt[,U2.pt..] OUT.pt [SCALE] : T for train2.py from the bound at nodes and midpoints: node values (linear between 1025 angles), and a raise per pair of cells and angle bin so that T >= bound at the midpoints too.
Several U: least value of all. The raise is a sample (midpoints), not a bound."""
import sys,time; import numpy as np,torch; torch.set_num_threads(8); t0=time.time(); U=None
for f in sys.argv[1].split(','):
    d=torch.load(f,weights_only=False,mmap=True); U=d['U'].clone() if U is None else torch.minimum(U,d['U'])
NS=d['NS']; o=torch.load('T71.pt',weights_only=False,mmap=True); ZE=o['ZE']; ZB=len(ZE)-1; TT=U[::2,::2].clone(); B=len(NS); Z=torch.zeros(B,B,ZB)
rs=lambda e:torch.stack([e[...,a:b+1].amax(-1) for a,b in zip(ZE[:-1],ZE[1:])],-1).clamp(min=0)
for i in range(B-1):          # cell row i: midpoints (mid, mid), (node, mid), (mid, node)
    a=TT[i]; b=TT[i+1]; m=(a+b)/2; mm=(m[1:]+m[:-1])/2; r=rs(U[2*i+1,1::2]-mm)
    for k,z in ((2*i,a),(2*i+2,b)): r=torch.maximum(r,rs(U[k,1::2]-(z[1:]+z[:-1])/2))
    e=rs(U[2*i+1,::2]-m); r=torch.maximum(r,torch.maximum(e[1:],e[:-1])); Z[i,:B-1]=r
Z=torch.maximum(Z,Z.transpose(0,1)); torch.save({'TT':TT,'Z':Z,'NS':NS,'q':o['q'],'ZE':ZE},sys.argv[2]); import shutil; shutil.copy('T72.pt.side.npz',sys.argv[2]+'.side.npz')
E_=[0,.05,.3,1,1.9,2.1,4,9,14,60]; m=NS[:-1]; g=[np.where((m>=x)&(m<y))[0] for x,y in zip(E_[:-1],E_[1:])]; print('%.0fs; mean raise by region of the two distances'%(time.time()-t0))
for i,a in enumerate(g): print('%-5g'%E_[i],' '.join('%.2f'%Z[a][:,b].mean() for b in g[:i+1]))
