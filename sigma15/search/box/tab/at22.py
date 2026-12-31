"""at22.py : the pair term and its bounds next to (2, 2) at small angles: triangles (t, 2, 2)"""
import sys; sys.path[:0]=['box/tab']; from gram2 import *; torch.set_num_threads(4); A=[0,1,2,4,8,11,12,13,16,24,40]
for r,s in ((2.0014,2.0014),(1.9986,2.0014),(1.9986,1.9986),(2.02,2.0014)):
    Zt=Strings([(r,r+1e-7),(s,s+1e-7)],2048,32,2,0,P=1,DM=6); print((r,s),'angle steps',A); print('  thin A',*['%.2f'%x for x in Zt.bound([0],Zt,[1],mode='A')[0][0,0,0,0][A].tolist()])
    for st in ((.25,1024,32,2,6,8),(.25,2048,32,2,6,8),(.25,2048,32,4,6,8),(.125,2048,32,4,6,8)):
        f,na,nu,ns,DM,PN=st; Z=Strings([cell(r,f*h0(r)),cell(s,f*h0(s))],na,nu,ns,0,P=PN,DM=DM); m,l,e,v,=Z.bound([0],Z,[1]); _,_,L=Z.bound([0],Z,[1],parts=True); a=m[0,0].amax((0,1))+l[0,0]; T=torch.maximum(a[1:],a[:-1])+e[0,0].amax(0)+v[0,0]; n=na//2; rp=lambda T:T.repeat_interleave(1024//n) if n<=1024 else T.reshape(1024,-1).amax(-1)
        print('  ',st,*['%.2f'%x for x in rp(T)[A].tolist()],'cap %.2f'%float(min(cap(Z,[0,1]))),'at step 12:',' '.join('%s %.2f'%(k,float(x[0,0][12*na//2048])) for k,x in L.items()))
