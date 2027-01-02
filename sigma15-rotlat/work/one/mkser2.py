"""mkser2.py: like mkser.py, with a warm start from coarser grids. args: Q its raiseS raiseB OUT"""
from fit import *
Q,it,rS,rB,out=float(sys.argv[1]),int(sys.argv[2]),float(sys.argv[3]),float(sys.argv[4]),sys.argv[5]; U=2**32; r=np.arange(56,120,.004); G=[(256,443),(512,887)]
fo=open(out+'.txt','w'); orb={}; vs=[]
for nm,rr in (('S',rS),('B',rB)):
    z=None
    for (Na,Nb),n in zip(G,(2*it,it)):
        f=np.load('/tmp/one/F_%d_%d.npz'%(Na,Nb))[nm].astype(float); P=Sp(Na,Nb,Q); o0=P.ids[(0,0)]
        if z is not None: # the dual part z - x lives where P touches f: enlarge it by repetition
            e=z-x; i=np.minimum((np.arange(Na)*e.shape[0])//Na,e.shape[0]-1); j=np.minimum((np.arange(Nb)*e.shape[1])//Nb,e.shape[1]-1); z=P.syn(a)+e[np.ix_(i,j)]
        t=time.time(); a,x,dl,z=P.major(f,n,z=z); print(nm,Na,'loss %.4f shift %.4f %.0fs'%(a[o0]+dl-f.mean(),dl,time.time()-t),flush=True)
    a[o0]+=dl+rr; A=np.round(a*U).astype(np.int64); orb[nm]=A; N,c=P.ser(A.astype(float)); c=np.round(c).astype(np.int64)
    print('%s %d %d'%(nm,c[0],len(N)-1),file=fo); [print(int(n),int(q),file=fo) for n,q in zip(N[1:],c[1:])]; v=scan(N,c/U,r); vs.append(v); print(nm,'mean %.4f raise %.3f sup %.4f at %.2f'%(c[0]/U,rr,v.max(),r[v.argmax()]),flush=True)
num=np.bincount(P.id[P.sel],P.mult(np.arange(P.M)[:,None],np.arange(P.K)[None])[P.sel],P.no)
print('S+B/2 %.4f S+B %.4f'%((vs[0]+vs[1]/2).max(),(vs[0]+vs[1]).max())); fo.close(); np.savez(out+'-orbits.npz',mn=np.array(P.can),S=orb['S'],B=orb['B'],num=num,Q=Q,U=U)
