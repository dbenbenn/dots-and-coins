import sys; sys.path[:0]=['exact','box','.']; from pair import *; from fastv import D_
for r,b in ((.7,15),(2.004,15),(3.47,15),(20.1,14)):
    c=cell(r,h0(r)); na=1024; u=(np.pi/6*b/16,np.pi/6*(b+1)/16); buf=np.zeros((1,13,na),f32); D_.digits(1,P_(np.array([c[0]])),d(u[0]),d(u[1]),na,12,d(1/36),32,P_(buf))
    for K in ((2,1),(4,2)): X,wt=strings(c,*u,na,K=K,P=1); F=wt>.9999; e=(X['m0'][1][F]-torch.tensor(buf[0,1:])[F]).abs(); print(r,K,'digits against sampler: max %.4f mean %.6f'%(e.max(),e.mean()))
