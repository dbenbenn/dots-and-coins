"""crit5.py SEED FAR : vertex of a lens with models. s = max(s1, s2), e = max(s, min(e1, e2)), length = max(0, min of the four e_i - s_j). Unit: tile, n = 512.
Each s_i, e_i, e_i - s_j is a quadratic model +- del. D(f) = sum of |coefficients| but the pure z ones + |zz|/P^2 + del bounds the distance of f from the chord of its nodes (center of the box).
max and min are 1-Lipschitz: error <= max D(f) + max |difference of travels| / 4, over the functions that matter (others are larger, or smaller, on the whole box). del: 3 x the sampled remainder."""
import sys,numpy as np; rng=np.random.default_rng(int(sys.argv[1])); far=int(sys.argv[2]); S3=3**.5; U=512/2/np.pi; P=8
h0=lambda r:max(2e-4,.0216*r) if r<.3 else min(.0054*r,.016); G=np.linspace(-1,1,5); X,Y,Z=np.meshgrid(G,G,G,indexing='ij'); B=np.stack([X*0+1,X,Y,Z,X*X,Y*Y,Z*Z,X*Y,X*Z,Y*Z],-1).reshape(-1,10); FIT=np.linalg.pinv(B)
for dep in (0,1,2,3):
    o=[]; tries=nom=0
    while len(o)<120 and tries<25000:
        tries+=1; r0=float(rng.uniform(9,40)) if far else float(10**rng.uniform(-.5,1)); rho=h0(r0)/2; nu=int(rng.choice([8,16,32])); hu=np.pi/12/nu/2**dep; u0=rng.uniform(hu,np.pi/6-hu); hv=.5/2**dep; v0=rng.uniform(hv,1-hv); b=int(rng.integers(12)); w=lambda u:np.clip(np.tan(u)**2*36-b,0,1)
        if w(u0-hu)<=0 or 0<w(u0-hu)<1<=w(u0+hu): continue
        L_=int((r0+3)/S3)+1; i,j=rng.integers(-2*L_,2*L_+1),rng.integers(-L_,L_+1); l=2*i+(j&1)+1j*S3*j; l2=l+[2,1+1j*S3,-1+1j*S3][rng.integers(3)]
        if min(abs(l),abs(l2))<1e-9 or max(abs(abs(l)-r0),abs(abs(l2)-r0))>2.4: continue
        def ends(x,y,z):
            sg=1+(b+w(u0+hu*x)*(v0+hv*y))/36; q=np.sqrt(sg); e=np.exp(1j*(u0+hu*x)); r=r0+rho*z; out=[]; f0=None
            for a in (l,l2):
                c=a+q*e; R=abs(c); g=(r*r+R*R-sg)/(2*r*R); c0=a+np.sqrt(1+(b+w(u0)*v0)/36)*np.exp(1j*u0); m=np.angle(c0); m=m if f0 is None else f0+(m-f0+np.pi)%(2*np.pi)-np.pi; f0=m; h=np.arccos(np.clip(g,-1,1)); f=m+np.angle(c/c0); out+=[((f-h)*U,(f+h)*U,(g>=1).any())]
            return out
        A=ends(X,Y,Z)
        if A[0][2] or A[1][2]: continue
        s,t=np.maximum(A[0][0],A[1][0]),np.minimum(A[0][1],A[1][1])
        if (t<=s).all() or ((t>s).all() and ((A[0][0]>A[1][0]).all() or (A[0][0]<A[1][0]).all()) and ((A[0][1]>A[1][1]).all() or (A[0][1]<A[1][1]).all())): continue
        F={'s1':A[0][0],'s2':A[1][0],'e1':A[0][1],'e2':A[1][1]}; M={}
        for k,f in F.items(): c=FIT@f.ravel(); M[k]=(c,3*abs(B@c-f.ravel()).max())
        for i in '12':
            for j in '12': M['e'+i+'s'+j]=(M['e'+i][0]-M['s'+j][0],M['e'+i][1]+M['s'+j][1])
        D=lambda m:abs(m[0][[1,2,4,5,7,8,9]]).sum()+abs(m[0][6])/P**2+m[1]; rg=lambda m:(m[0][0]-abs(m[0][1:]).sum()-m[1],m[0][0]+abs(m[0][1:]).sum()+m[1]); tr=lambda m:2*(abs(m[0][3])+0*2*abs(m[0][6]))/P*np.sign(m[0][3])
        def ex(ks,big,zero=False):       # functions that matter for max (big) or min
            r={k:rg(M[k]) for k in ks}
            if big: lim=max(a[0] for a in r.values()); ks=[k for k in ks if r[k][1]>lim-1e-12]
            else: lim=min(a[1] for a in r.values()); ks=[k for k in ks if r[k][0]<lim+1e-12]
            t=[tr(M[k]) for k in ks]+([0] if zero else []); return max(D(M[k]) for k in ks)+(max(t)-min(t))/4
        ps=ex(['s1','s2'],True); pl=ex(['e1s1','e1s2','e2s1','e2s2'],False,True); pe=max(ex(['e1','e2'],False),0); pe=min(max(ps,pe)+0,ps+pl); d=max(ps,pe,pl)
        n=lambda z:(lambda q:(lambda s_,t_:(s_,max(s_,t_)))(max(q[0][0],q[1][0]),min(q[0][1],q[1][1])))(ends(0.,0.,z)); p=rng.integers(P); za=-1+2*p/P; zb=za+2/P; n0,n1=n(za),n(zb); es=0; el=0
        for o_ in (0,.5,1):
            q=ends(X,Y,za+(zb-za)*o_); s=np.maximum(q[0][0],q[1][0]); t=np.maximum(s,np.minimum(q[0][1],q[1][1])); x=s-(n0[0]*(1-o_)+n1[0]*o_); y=t-(n0[1]*(1-o_)+n1[1]*o_); es=max(es,abs(x).max(),abs(y).max()); el=max(el,abs(x-y).max())
        gp=max(abs(n1[0]-n0[0]),abs(n1[1]-n0[1]))/4; o.append((max(es,el),d,gp,el,pl))
    o=np.array(o); m=lambda v:'%8.4f'%np.median(v); print('vertex','far ' if far else 'near',dep,'n',len(o),'sampled d',m(o[:,0]),'proved',m(o[:,1]),' ratio of sums of (d + travel/4): %.2f (d 1.3 sampled: %.2f)'%((o[:,1]+o[:,2]).sum()/(o[:,0]+o[:,2]).sum(),(o[:,1]+o[:,2]).sum()/(1.3*o[:,0]+o[:,2]).sum()),' rest l: median ratio %.2f sums %.2f'%(np.median(o[:,4]/o[:,3]),o[:,4].sum()/o[:,3].sum()),'BAD %d'%(o[:,1]<o[:,0]*.999-1e-6).sum())
