"""mkser.py Na Nb Q its raiseS raiseB OUT: fits and writes the integer series (format: NOTES-B.md) and one/fit.npz for the checks"""
from fit import *; import os
Na,Nb,Q,it,rS,rB,out=int(sys.argv[1]),int(sys.argv[2]),float(sys.argv[3]),int(sys.argv[4]),float(sys.argv[5]),float(sys.argv[6]),sys.argv[7]
D=np.load('/tmp/one/F_%d_%d.npz'%(Na,Nb)); S=D['S'].astype(float); B=D['B'].astype(float); P=Sp(Na,Nb,Q); U=2**32; r=np.arange(56,120,.004)
fo=open(out+'.txt','w'); orb={}; o0=P.ids[(0,0)]; num=np.bincount(P.id[P.sel],P.mult(np.arange(P.M)[:,None],np.arange(P.K)[None])[P.sel],P.no); vs=[]
for nm,f,rr in (('S',S,rS),('B',B,rB)):
    a,x,dl,_=P.major(f,it); a[o0]+=dl+rr; A=np.round(a*U).astype(np.int64); orb[nm]=A; N,c=P.ser(A.astype(float)); c=np.round(c).astype(np.int64)
    print('%s %d %d'%(nm,c[0],len(N)-1),file=fo); [print(int(n),int(q),file=fo) for n,q in zip(N[1:],c[1:])]; v=scan(N,c/U,r); vs.append(v); print(nm,'mean %.4f shift %.4f raise %.3f sup %.4f at %.2f'%(c[0]/U,dl,rr,v.max(),r[v.argmax()]))
print('S+B/2 %.4f S+B %.4f'%((vs[0]+vs[1]/2).max(),(vs[0]+vs[1]).max())); fo.close(); can=np.array(P.can); np.savez(out+'-orbits.npz',mn=can,S=orb['S'],B=orb['B'],num=num,Q=Q,U=U)
