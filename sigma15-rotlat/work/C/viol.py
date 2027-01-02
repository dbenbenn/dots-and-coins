import sys; from lift3 import *; from adapt2 import SerC
def P_at(S,p,t):  # p: x,y,psi ; t per point
    v=np.zeros((2,len(p)))
    for b in np.array_split(np.arange(len(p)),max(1,len(p)//2000)): X=np.exp(2j*np.pi*(p[b,:2]@S.q.T)); E=np.exp(1j*np.outer(p[b,2],S.m)); 
    for b in np.array_split(np.arange(len(p)),max(1,len(p)//2000)):
        X=np.exp(2j*np.pi*(p[b,:2]@S.q.T)); E=np.exp(1j*np.outer(p[b,2],S.m))
        for k in (0,1): v[k,b]=np.einsum('iq,iq->i',X,E@S.c[k].T).real
    return (1-t)*v[0]+t*v[1]
if __name__=='__main__':
    S=SerC(sys.argv[1]); si=int(sys.argv[2]); r=np.random.default_rng(7); N=60000; t=r.random(N); p=np.stack([2*r.random(N),3**.5*r.random(N),np.pi/3*r.random(N),S.z0+S.dz*t],1); v=P_at(S,p,t); h=hpt(p,si); H=h[:,1] if si else h[:,0]; g=v-H; print('mean gap',g.mean(),'violation mean',np.maximum(-g,0).mean(),[(e,(g<-e).mean()) for e in (.02,.05,.1,.2,.4)])
    i=np.argsort(g)[:25]
    for k in i:
        x,y,a,z=p[k]; w=np.array([z*np.cos(a),z*np.sin(a)]); X=np.array([x,y])
        def dl(u): b=round(u[1]/S3) ; return min(np.hypot(u[0]-2*i-j,u[1]-S3*j) for j in range(int(b)-1,int(b)+2) for i in range(-3,4))
        S3=3**.5; print('gap %.3f H %s P %.3f  psi %.2f deg; dist to lattice: X %.3f X-w %.3f w %.3f'%(g[k],h[k].round(3),v[k],np.degrees(a),dl(X),dl(X-w),dl(w)))
