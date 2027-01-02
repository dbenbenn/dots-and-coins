"""joint.py CERT z.. : two-far triangle (x, x+w), |w|=z: everything that depends on the far sides as ONE average: S' of both sides, pair terms of all three corners, credits; sup over r in [56,90], angle, against (a) the limit, (b) the sum of the separate bounds used in ft.py"""
import sys; ce=sys.argv[1]; zz=[float(a) for a in sys.argv[2:]]; sys.path.insert(0,'rotlat'); from far import *; torch.set_num_threads(3); torch.set_default_dtype(torch.float32)
d=torch.load(ce,weights_only=False); p=d['p']; b3=(torch.arange(12)>=3).float(); th=(p[:12].clamp(0,1)*b3).float(); la=(p[12:].clamp(0,1)*b3+(1-b3)).float()
c=(torch.stack([(th-.5385).clamp(min=0),(th-.218)/2,(th-.0384)/3,th/4]).amax(0).clamp(min=0)).float()
class P_:
    def __init__(s,N,seed):
        Z=s.Z=Q_(N,seed=seed); l=Z.l; s.w=Z.w.float(); q=Z.q.float(); s.la=la[l]; s.th=th[l]; s.c=c[l]; s.aM=-(q[:,1]+q[:,3])*s.w; s.bN=(q[:,2]+q[:,4]+q[:,5])*s.w; s.w3=(l<3).float()
        s.KD,s.KX,s.KN=Z.KDD.float()*s.w3,Z.KDN.float()*s.w3,-Z.KNN.float()
    def F(s,X,X2,Rw):
        Z=s.Z; M,N=[a.float() for a in Z.MN(X)]; M2,N2=[a.float() for a in Z.MN(X2)]; Mz,Nz=[a.float() for a in Z.MN(Rw)]; D,D2,Dz=M-N,M2-N2,Mz-Nz; la,w=s.la,s.w
        side=lambda M,N:2/13*(s.aM*M-s.bN*la*N)+((M-N)*s.th+N*la*s.c)*w*(2/182+1/14)
        nf=lambda D,N:-(s.KD*D*Dz+s.KX*(D*Nz+N*Dz))+s.KN*la*N*Nz
        return (side(M,N)+side(M2,N2)+nf(D,N)+nf(D2,N2)-(s.KD*D*D2+s.KX*(D*N2+N*D2))+s.KN*la*la*N*N2).sum().item()
if __name__=='__main__':
    S=P_(1<<14,3); V=P_(1<<17,7); g=np.random.default_rng(1)
    for z in zz:
        # at the center a: near partner at w, far partner at X; at b = a + w: far partner at X - w, near at -w (symmetric under y -> -y: same average); at x: partners -X, w - X  ~ X, X - w
        f=lambda S,r,t:S.F(S.Z.rot(r*math.cos(t),r*math.sin(t)),S.Z.rot(r*math.cos(t)-z,r*math.sin(t)),S.Z.rot(z,0))
        lim=V.F(V.Z.X,V.Z.X-V.Z.rot(z,0),V.Z.rot(z,0)); P=[]
        for k in range(700): r=56+z+34*g.random()**2; t=2*np.pi*g.random(); P.append((f(S,r,t),r,t))
        P.sort(reverse=True); o=[]
        for v,r,t in P[:10]:
            v=f(V,r,t)
            for k in range(25):
                h=.3*10**(-2*g.random()); r1=max(56,r+h*g.normal()); t1=t+h*3*g.normal()/r*(1 if g.random()<.6 else 10); v1=f(V,r1,t1)
                if v1>v: v,r,t=v1,r1,t1
            o.append((v,r,t%6.2832))
        o.sort(reverse=True); print('z %.3f limit %.2f sup %.2f'%(z,lim,o[0][0]),[tuple(round(a,2) for a in q) for q in o[:3]],flush=True)
