"""crit4.py SEED : boxes with a tangency or a vertex, and boxes without an arc. Unit: tile, n = 512.
Range of h on the box: 4 r R sin^2(h/2) = (q + R - r)(q + r - R), each factor in a range (one table entry sup(q-R), inf(q-R), sup(R+q), inf(R+q) per disk and box, then r alone).
H+ : r- R- H^2 (1 - H^2/12) >= A+ B+, H <= pi/2; H- : r+ R+ H^2 <= A- B-. d >= max(range end - node) for the start, the end and the length; nodes = center of the box.
Compared with units.cpp: max(es, ee, el) sampled on 27 points. P = 8 sub-intervals of the distance."""
import sys,numpy as np; rng=np.random.default_rng(int(sys.argv[1]) if len(sys.argv)>1 else 0); S3=3**.5; U=512/2/np.pi
h0=lambda r:max(2e-4,.0216*r) if r<.3 else min(.0054*r,.016); G=np.linspace(-1,1,5); X,Y,Z=np.meshgrid(G,G,G,indexing='ij'); P=8
def H(r,R,q): g=(r*r+R*R-q*q)/(2*r*R); return np.arccos(np.clip(g,-1,1))
def hp(M,rR):                          # smallest H with rR H^2 (1 - H^2/12) >= M
    if M<=0: return 0.
    t=M/rR; d=1-t/3; return min(np.pi/2,(6*(1-d**.5))**.5) if d>=0 else np.pi/2
for lensq in (0,1):
  for far in (0,1):
    for dep in (0,1,2,3,4):
        o=[]; none=[0,0]; tries=0
        while len(o)<250 and tries<60000:
            tries+=1; r0=float(rng.uniform(9,40)) if far else float(10**rng.uniform(-.5,1)); rho=h0(r0)/2; nu=int(rng.choice([8,16,32])); hu=np.pi/12/nu/2**dep; u0=rng.uniform(hu,np.pi/6-hu); hv=.5/2**dep; v0=rng.uniform(hv,1-hv); b=int(rng.integers(12)); w=lambda u:np.clip(np.tan(u)**2*36-b,0,1)
            if w(u0+hu)<=0: continue
            sg=1+(b+w(u0+hu*X)*(v0+hv*Y))/36; q=np.sqrt(sg); L_=int((r0+3)/S3)+1; i,j=rng.integers(-2*L_,2*L_+1),rng.integers(-L_,L_+1); l=2*i+(j&1)+1j*S3*j
            if abs(l)==0 or abs(abs(l)-r0)>2.4: continue
            e=np.exp(1j*(u0+hu*X)); ls=[l] if not lensq else [l,l+[2,1+1j*S3,-1+1j*S3][rng.integers(3)]]; c=[a+q*e for a in ls]; R=[abs(a) for a in c]; r=r0+rho*Z
            g=[(r*r+a*a-sg)/(2*r*a) for a in R]
            if not lensq:
                if (g[0]<1).all(): continue
                if (g[0]>=1).all():
                    none[0]+=1; none[1]+=((R[0]-q).min()-1e-6<r0+rho) and ((R[0]+q).max()+1e-6>r0-rho); continue
            elif any((a>=1).any() for a in g): continue
            f0=[np.angle(a[2,2,2]) for a in c]; f0[1:]=[f0[0]+(x-f0[0]+np.pi)%(2*np.pi)-np.pi for x in f0[1:]]; f=[x+np.angle(a/a[2,2,2]) for x,a in zip(f0,c)]
            def arc(r_,ix):              # ends for distance r_ at grid index or everywhere
                s=[(f_ if ix is None else f_[2,2,2])-H(r_,R_ if ix is None else R_[2,2,2],q if ix is None else q[2,2,2]) for f_,R_ in zip(f,R)]; t=[2*(f_ if ix is None else f_[2,2,2])-x for f_,x in zip(f,s)]
                s=np.maximum.reduce(s); return s,np.maximum(s,np.minimum.reduce(t))
            if lensq:
                s,t=arc(r,None); a=f[0]-H(r,R[0],q),f[1]-H(r,R[1],q)
                if (t<=s).all() or ((t>s).all() and ((a[0]>a[1]).all() or (a[0]<a[1]).all())): continue
            p=rng.integers(P); ra=r0-rho+2*rho*p/P; rb=ra+2*rho/P; n0,n1=arc(ra,1),arc(rb,1); es=ee=el=0
            for o_ in (0,.5,1):
                s,t=arc(ra+(rb-ra)*o_,None); x=s-(n0[0]*(1-o_)+n1[0]*o_); y=t-(n0[1]*(1-o_)+n1[1]*o_); es=max(es,abs(x).max()); ee=max(ee,abs(y).max()); el=max(el,abs(x-y).max())
            rg=[]
            for f_,R_ in zip(f,R):
                Ap,Am,Bp,Bm=(q+R_).max(),(q+R_).min(),(q-R_).max(),(q-R_).min(); Rm,Rp=R_.min(),R_.max(); hi=hp(max(0,Ap-ra)*max(0,Bp+rb),ra*Rm); lo=(max(0,Am-rb)*max(0,Bm+ra)/(rb*Rp))**.5; rg.append((f_.min(),f_.max(),min(lo,hi),hi))
            Sm,Sp=max(a[0]-a[3] for a in rg),max(a[1]-a[2] for a in rg); Em,Ep=min(a[0]+a[2] for a in rg),min(a[1]+a[3] for a in rg); Lp=min([2*a[3] for a in rg]+[max(0,Ep-Sm)]); Lm=max(0,Em-Sp) if lensq else 2*rg[0][2]; Em=max(Em,Sm);Ep=max(Ep,Sp)
            dv=lambda lo,hi,a,b:max(hi-min(a,b),max(a,b)-lo); d=[dv(Sm,Sp,n0[0],n1[0]),dv(Em,Ep,n0[1],n1[1]),dv(Lm,Lp,n0[1]-n0[0],n1[1]-n1[0])]; gp=max(abs(n1[0]-n0[0]),abs(n1[1]-n0[1]))/4
            o.append((max(es,ee,el)*U,max(d)*U,gp*U,el*U,d[2]*U))
        if not o: continue
        o=np.array(o); m=lambda v:'%8.4f'%np.median(v); print('vertex ' if lensq else 'tangent','far ' if far else 'near',dep,'n',len(o),'sampled d',m(o[:,0]),'proved',m(o[:,1]),' ratio of sums of (d + travel/4): %.2f  (d 1.3 sampled: %.2f)'%((o[:,1]+o[:,2]).sum()/(o[:,0]+o[:,2]).sum(),(o[:,1]+o[:,2]).sum()/(1.3*o[:,0]+o[:,2]).sum()),' rest l: %.2f'%(o[:,4].sum()/max(o[:,3].sum(),1e-9)),'BAD %d'%(o[:,1]<o[:,0]*.999).sum(),'' if lensq else 'no arc: %d boxes, not shown by the one comparison %d'%tuple(none))
