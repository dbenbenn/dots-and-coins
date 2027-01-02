"""joint2.py z.. : weak scheme (far partners: bands 0..2 only): sup over r >= 56 and the angle of J_z = S'(x) + S'(x') + T'(x,w) + T'(x',w) + T'(x,x') as one average, and of its parts"""
import sys; zz=[float(a) for a in sys.argv[1:]]; sys.path.insert(0,'rotlat'); from far import *; torch.set_num_threads(2)
class P_:
    def __init__(s,N,seed):
        Z=s.Z=Q_(N,seed=seed); k=(Z.l<3).nonzero()[:,0]
        for n in ('w','r','y','yh','l','q','a','X','cs','sn','KDD','KDN','KNN'): setattr(Z,n,getattr(Z,n)[k])
        s.a=-(Z.q[:,1]+Z.q[:,3])*Z.w*2/13; s.b=(Z.q[:,2]+Z.q[:,4]+Z.q[:,5])*Z.w*2/13
    def F(s,X,X2,W,parts=False):
        Z=s.Z; M,N=Z.MN(X); M2,N2=Z.MN(X2); Mz,Nz=Z.MN(W); D1,D2,D3=M-N,M2-N2,Mz-Nz
        T=lambda d,n,e,m:-(Z.KDD*d*e+Z.KDN*(d*m+n*e)+Z.KNN*n*m).sum().item()
        o=[(s.a*M-s.b*N).sum().item(),(s.a*M2-s.b*N2).sum().item(),T(D1,N,D3,Nz),T(D2,N2,D3,Nz),T(D1,N,D2,N2)]; return o if parts else sum(o)
if __name__=='__main__':
    S=P_(1<<13,3); V=P_(1<<17,7); g=np.random.default_rng(1)
    for z in zz:
        f=lambda S,r,t,p=False:S.F(S.Z.rot(r*math.cos(t),r*math.sin(t)),S.Z.rot(r*math.cos(t)-z,r*math.sin(t)),S.Z.rot(z,0),p)
        lim=V.F(V.Z.X,V.Z.X-V.Z.rot(z,0),V.Z.rot(z,0),True); P=[]
        for k in range(900): r=56+z+30*g.random()**2; t=2*np.pi*g.random(); P.append((f(S,r,t),r,t))
        P.sort(reverse=True); o=[]
        for v,r,t in P[:8]:
            v=f(V,r,t)
            for k in range(20):
                h=.3*10**(-2*g.random()); r1=max(56,r+h*g.normal()); t1=t+h*3*g.normal()/r*(1 if g.random()<.6 else 10); v1=f(V,r1,t1)
                if v1>v: v,r,t=v1,r1,t1
            o.append((v,r,t%6.2832))
        o.sort(reverse=True); b=o[0]; print('z %.3f limit %.2f sup %.2f at r %.2f t %.2f; parts limit %s sup %s'%(z,sum(lim),b[0],b[1],b[2],np.round(lim,2),np.round(f(V,b[1],b[2],True),2)),flush=True)
