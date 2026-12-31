"""coin.py : far pairs at coincident distances and angle 0 (= 60 degrees by symmetry: triangles d, d, d): thin values in the modes F and A, and the bounds of some settings, at the distances x, x + e"""
import sys; sys.path[:0]=['box/tab']; from gram2 import *; torch.set_num_threads(4)
for x in (50.1,20.1,12.17):
    ee=(0,.03,.08,.2); Zt=Strings([(x+e,x+e+1e-7) for e in ee],2048,16,2,0,P=1,DM=5)
    for mo in 'FA': t=Zt.bound([0],Zt,range(4),mode=mo)[0][0,:,0,0]; print(x,'thin',mo,'e = 0 .03 .08 .2 at angle steps 0, 1, 4, 12:',' | '.join(' '.join('%.2f'%v for v in t[k,[0,1,4,12]].tolist()) for k in range(4)))
    for st in ((1,1024,16,1,4,8,'F'),(.5,1024,16,1,4,8,'F'),(1,1024,16,1,4,8,'A'),(.5,1024,16,1,4,8,'A'),(.5,2048,16,1,4,8,'A'),(.25,2048,16,2,4,8,'A')):
        f,na,nu,ns,DM,PN,mo=st; Z=Strings([(x+e-f*.008,x+e+f*.008) for e in ee],na,nu,ns,int(mo=='F'),P=PN,DM=DM); m,l,ec,v=Z.bound([0],Z,range(4)); T=(m[0].amax((1,2))+l[0]); T=torch.maximum(T[:,1:],T[:,:-1])+ec[0].amax(1)+v[0]; c=cap(Z,range(4)); T=torch.minimum(T,torch.tensor(np.minimum(c[0],c))[:,None]); q=na//1024; T=T.reshape(4,1024//2*2//1,-1).amax(-1) if q==2 else T.repeat_interleave(2,-1); print('   ',st,' | '.join(' '.join('%.2f'%v for v in T[k,[0,1,4,12]].tolist()) for k in range(4)),'cap %.2f'%c[0])
