"""crit.py SEED : the criterion for `del` (lean: Model.lean) against the sampled remainder, on boxes of real strings; how often it forces a split, with one model shared by G bands.
f = g/2 with X0 = point on the circle, Q0 = q0 u0, l = lattice point; a = X0.l, a' = X0^.l, k = Q0.l, k' = Q0^.l, d = X0.Q0, d' = X0^.Q0 (^ = quarter turn), R = |X0|^2, r = r0 (1 + rho z), q = q0 (1 + kap y), u = u0 + hu x."""
import sys,numpy as np; rng=np.random.default_rng(int(sys.argv[1]) if len(sys.argv)>1 else 0); S3=3**.5
def end(l,r,q,u,E):
    c=l+q*np.exp(1j*u); R=abs(c); g=(r*r+R*R-q*q)/(2*r*R); return np.where(g<1,np.angle(c)+E*np.arccos(np.clip(g,-1,1)),np.nan)
def crit(l,r0,q0,u0,hu,kap,rho,E,sharp=False):
    b=float(end(l,r0,q0,u0,E))
    if np.isnan(b): return None
    X=r0*np.exp(1j*b); Q=q0*np.exp(1j*u0); dot=lambda v,w:(v.conjugate()*w).real; per=lambda v,w:(v.conjugate()*w).imag
    a,a_,k,k_,d,d_=dot(X,l),per(X,l),dot(Q,l),per(Q,l),dot(X,Q),per(X,Q); R=r0*r0; s=a_+d_; A=a+d          # f_beta = -s
    p,q,v=(k_+d_)*hu/s,(k-d)*kap/s,(R-A)*rho/s
    # second derivatives: f_bb = A, f_bx = -d hu, f_by = -d' kap, f_bz = -s rho, f_xx = (d-k) hu^2, f_xy = (k'+d') hu kap, f_xz = d' hu rho, f_yz = -d kap rho, f_zz = R rho^2
    xx=(A*p*p-2*d*hu*p+(d-k)*hu*hu)/s/2; yy=(A*q*q-2*d_*kap*q)/s/2; zz=(A*v*v-2*s*rho*v+R*rho*rho)/s/2
    xy=(A*p*q-d*hu*q-d_*kap*p+(k_+d_)*hu*kap)/s; xz=(A*p*v-d*hu*v-s*rho*p+d_*hu*rho)/s; yz=(A*q*v-d_*kap*v-s*rho*q-d*kap*rho)/s
    B1=abs(p)+abs(q)+abs(v); B2=abs(xx)+abs(yy)+abs(zz)+abs(xy)+abs(xz)+abs(yz); b1=B1+2*B2; b2=2*B2; t1=b1+hu; L=abs(l); N1,N2,N3=r0*L,q0*L,r0*q0; mu=rho+kap+rho*kap
    T=N1*((1+rho)*b1*(b1*b1+3*b2)+3*rho*(b1*b1+b2))+N2*hu*hu*((1+kap)*hu+3*kap)+N3*((1+mu)*t1*(t1*t1+3*b2)+3*(mu+rho*kap)*(t1*t1+b2)+6*rho*kap*t1)
    if sharp:          # sines of the center instead of 1: |a'| + |a| bb bounds the sine part on the box
        bb=B1+B2; sa=min(N1,abs(a_)+abs(a)*bb); sd=min(N3,abs(d_)+abs(d)*(bb+hu)); sk=min(N2,abs(k_)+abs(k)*hu)
        T=(1+rho)*(sa*b1**3+3*N1*b1*b2)+3*rho*(N1*b1*b1+sa*b2)+hu*hu*((1+kap)*hu*sk+3*kap*N2)+(1+mu)*(sd*t1**3+3*N3*t1*b2)+3*(mu+rho*kap)*(N3*t1*t1+sd*b2)+6*rho*kap*t1*sd
    De=T/6/abs(s)*1.1; ok=False
    for _ in range(10):
        bb=B1+B2+De; ga=abs(s)-N1*(rho+(1+rho)*bb)-N3*(mu+(1+mu)*(bb+hu))
        if ga>0 and T/6<=ga*De: ok=True; break
        De*=1.4
        if ga<=0 and _>4: break
    return (b,p,q,v,xx,yy,zz,xy,xz,yz),(De if ok else np.inf),(ga/abs(s) if ok else 0)
G3=np.linspace(-1,1,5); Xg,Yg,Zg=np.meshgrid(G3,G3,G3,indexing='ij')
def sampled(l,r0,q0,u0,hu,kap,rho,E,m):
    t=end(l,r0*(1+rho*Zg),q0*(1+kap*Yg),u0+hu*Xg,E)
    if np.isnan(t).any(): return np.nan
    b,p,q,v,xx,yy,zz,xy,xz,yz=m; M=b+p*Xg+q*Yg+v*Zg+xx*Xg**2+yy*Yg**2+zz*Zg**2+xy*Xg*Yg+xz*Xg*Zg+yz*Yg*Zg; return abs(np.angle(np.exp(1j*(t-M)))).max()
if __name__=='__main__':
    h0=lambda r:max(2e-4,.0216*r) if r<.3 else min(.0054*r,.016); SH=len(sys.argv)>2; NB=700
    print('sharp' if SH else 'plain','| shape error dq = 2(|xx|+|yy|)/3+|xy| of the box, unit 1e-3 tile, n = 512; error = dq + del')
    print('      G  depth fails%  dq(med)  sampled*1.3(med)  proved(med)  proved>dq%   sum of errors proved/sampled (boxes with error < 50)')
    for far in (0,1):
        for G in (1,4):
            for dep in (0,1,2):
                out=[]; n=0
                while len(out)<NB:
                    r0=float(rng.uniform(9,40)) if far else float(10**rng.uniform(-.5,1)); nu=int(rng.choice([8,16,32])); hu=np.pi/12/nu/2**dep; u0=rng.uniform(hu,np.pi/6-hu); rho=h0(r0)/2/r0*rng.choice([.5,1,2])
                    g=rng.integers(12//G); q1,q2=np.sqrt(1+g*G/36),np.sqrt(1+(g+1)*G/36); q0=(q1+q2)/2; kap=(q2-q1)/(q1+q2); L_=int((r0+3)/S3)+1; i,j=rng.integers(-2*L_,2*L_+1),rng.integers(-L_,L_+1); l=2*i+(j&1)+1j*S3*j; E=rng.choice([-1,1])
                    if abs(l)==0 or abs(abs(l)-r0)>2.4: continue
                    c=crit(l,r0,q0,u0,hu,kap,rho,E,SH)
                    if c is None: continue
                    t=sampled(l,r0,q0,u0,hu,kap,rho,E,c[0])
                    if np.isnan(t): continue
                    m=c[0]; out.append((t*1.3,c[1],2*(abs(m[4])+abs(m[5])/G**2)/3+abs(m[7])/G))          # the shape error is that of one band
                o=np.array(out)*512/(2*np.pi)*1e3; f=np.isfinite(o[:,1]); w=f&(o[:,1]+o[:,2]<50); md=lambda v:'%8.3f'%np.median(v)
                print('far ' if far else 'near','%2d %d %6.1f'%(G,dep,100*(~f).mean()),md(o[:,2]),md(o[:,0]),md(np.where(f,o[:,1],1e9)),'%8.1f'%(100*(o[:,1]>o[:,2]).mean()),'%8.2f'%((o[w,1]+o[w,2]).sum()/(o[w,0]+o[w,2]).sum()),'BAD' if (o[f,1]<o[f,0]/1.3*.999-1e-6).any() else '')
