"""deltest.py SEED : analytic remainder of the quadratic model of an arc end against the true one, over random boxes.
End: g = r^2 + L^2 - 2 r L cos(b - lam) + 2 q (L cos(u - lam) - r cos(b - u)) = 0, q = sqrt(sig). Model B = Taylor polynomial of degree 2 of the end in (x, y, z) (u = u0 + hu x, sig = s0 + hs y, r = r0 + hr z).
Along a ray t in [0,1]: h(t) = g(model); h(0) = h'(0) = h''(0) = 0, so |g(model)| <= sup|h'''|/6, and |end - model| <= that / min |dg/db| over model +- del (checked self-consistently). h''' by the product rule from bounds of the derivatives of each factor."""
import sys,numpy as np; rng=np.random.default_rng(int(sys.argv[1]) if len(sys.argv)>1 else 0)
def end(l,r,s,u,E):
    q=np.sqrt(s); c=l+q*np.exp(1j*u); R=abs(c); a=(r*r+R*R-s)/(2*r*R); return np.where(abs(a)<1,np.angle(c)+E*np.arccos(np.clip(a,-1,1)),np.nan)
def mul(a,b): return (a[0]*b[0],a[1]*b[0]+a[0]*b[1],a[2]*b[0]+2*a[1]*b[1]+a[0]*b[2],a[3]*b[0]+3*a[2]*b[1]+3*a[1]*b[2]+a[0]*b[3])
def cosj(c,s,p1,p2):          # bounds of cos(p) and derivatives in t; c, s = bounds of |cos p|, |sin p| on the box, p1, p2 = bounds of |p'|, |p''|, p''' = 0
    return (c,s*p1,c*p1*p1+s*p2,s*p1**3+3*c*p1*p2)
out=[]; n=0
while len(out)<4000:
    n+=1; far=rng.random()<.5; r0=rng.uniform(9,40) if far else 10**rng.uniform(-.5,1); u0=rng.uniform(0,np.pi/6); s0=rng.uniform(1.01,1.32); L_=int(r0/1.7)+2; i,j=rng.integers(-L_,L_+1,2); l=2*i+j+1j*3**.5*j; E=rng.choice([-1,1])
    k=2.**-rng.integers(0,4); hu=np.pi/6/rng.choice([4,8,16,32])/2*k; hs=1/72*2.**-rng.integers(0,2); hr=min(.0054*r0,.016)*rng.choice([.5,1,2,4])/2
    if not 0<abs(l) or np.isnan(end(l,r0,s0,u0,E)): continue
    g=np.linspace(-1,1,7); X,Y,Z=np.meshgrid(g,g,g,indexing='ij'); T=end(l,r0+hr*Z,s0+hs*Y,u0+hu*X,E); b0=float(end(l,r0,s0,u0,E))
    if np.isnan(T).any(): continue          # tangency inside: other rule
    T=b0+np.angle(np.exp(1j*(T-b0))); e=.02; F=lambda x,y,z:float(np.angle(np.exp(1j*(end(l,r0+hr*z*e,s0+hs*y*e,u0+hu*x*e,E)-b0)))); I=np.eye(3)
    d1=np.array([F(*v)-F(*-v) for v in I])/2/e; H=np.zeros((3,3))
    for a in range(3):
        for b in range(3): H[a,b]=(F(*(I[a]+I[b]))-F(*(I[a]-I[b]))-F(*(I[b]-I[a]))+F(*(-I[a]-I[b])))/4/e/e
    P=np.stack([X,Y,Z]); mod=b0+np.einsum('i,i...->...',d1,P)+.5*np.einsum('ij,i...,j...->...',H,P,P); true=abs(T-mod).max()
    B1=abs(d1).sum(); B2=abs(H).sum(); lam=np.angle(l); L=abs(l); q0=np.sqrt(s0); A=B1+B2/2          # |b - b0| <= A; b' <= B1 + B2, b'' <= B2
    rj=(r0+hr,hr,0,0); r2=(0,0,0,6*hr*0); qm=np.sqrt(s0-hs); qj=(np.sqrt(s0+hs),hs/2/qm,hs**2/4/qm**3,3*hs**3/8/qm**5); trig=lambda p,w:(min(1,abs(np.cos(p))+w),min(1,abs(np.sin(p))+w))
    ph=cosj(*trig(b0-lam,A),B1+B2,B2); ps=cosj(*trig(b0-u0,A+hu),B1+B2+hu,B2); uu=cosj(*trig(u0-lam,hu),hu,0)
    h3=2*L*mul(rj,ph)[3]+2*L*mul(qj,uu)[3]+2*mul(qj,mul(rj,ps))[3]
    gb=abs(2*r0*L*np.sin(b0-lam)+2*q0*r0*np.sin(b0-u0)); De=1.5*h3/6/gb; gm=-1          # the slope has to hold on model +- del: guess del, check, enlarge
    for _ in range(12):
        A_=A+De; var=2*L*(hr*trig(b0-lam,A_)[1]+r0*trig(b0-lam,A_)[0]*A_)+2*((qj[0]*rj[0]-q0*r0)*trig(b0-u0,A_+hu)[1]+q0*r0*trig(b0-u0,A_+hu)[0]*(A_+hu)); gm=gb-var
        if gm<=0 or h3/6/gm<=De: break
        De*=1.5
    else: gm=-1
    if gm>0: h3=De*6*gm          # del = De, proved
    if gm>0 and h3/6/gm<true*(1-1e-3)-1e-7: gr=[max(abs(d1[a]-(end(l,r0+hr*(a==2)*1e-4,s0+hs*(a==1)*1e-4,u0+hu*(a==0)*1e-4,E)-end(l,r0-hr*(a==2)*1e-4,s0-hs*(a==1)*1e-4,u0-hu*(a==0)*1e-4,E))/2e-4) for a in range(3))]; print('BAD true %.3g bound %.3g gm/gb %.3f B1 %.3g B2 %.3g; first derivative differs from a finer one by %.3g; r %.4f s %.4f u %.4f l %s E %d hu %.4f hs %.4f hr %.4f'%(true,h3/6/gm,gm/gb,B1,B2,gr[0],r0,s0,u0,l,E,hu,hs,hr))
    out.append((true,h3/6/gm if gm>0 else np.inf,B1,r0,far,gm/gb))
o=np.array(out,float); ok=np.isfinite(o[:,1])
print('%d boxes; slope bound fails (needs splitting) in %.1f %%; bound < true: %d'%(len(o),100*(~ok).mean(),(o[ok,1]<o[ok,0]*(1-1e-3)-1e-7).sum()))
for nm,m in (('near',o[:,4]==0),('far',o[:,4]==1)):
    k=m&ok; q=np.quantile; print(nm,'true remainder quartiles (rad)',q(o[k,0],[.25,.5,.75,.95]).round(7),' bound',q(o[k,1],[.25,.5,.75,.95]).round(7),' ratio',q(o[k,1]/np.maximum(o[k,0],1e-9),[.25,.5,.75,.95]).round(1))
