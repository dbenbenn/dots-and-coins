"""strtest.py SEED SECS : tests the claims about single strings, without the slack of the other terms. Converged digits at a random distance inside the cell: exact arcs in the angle, midpoints NU x NV in (direction, level),
true area measure. Claims: (a) lo <= digit <= up; (b) |jump| <= gr; (c) digit - interpolation = dE + rho, |E| <= dl, |rho| <= rs: every partial sum over tiles i..j is at most dl(i-1) + dl(j) + sum of rs.
Allowance .004 for the converged digits themselves (compared with half the resolution)."""
import sys,time; seed,SECS=int(sys.argv[1]),float(sys.argv[2]); sys.path[:0]=['exact','box','.']; from pair import *; rng=np.random.default_rng(seed); t0=time.time(); LIB.settol(d(1e-3)); S3=3**.5; PN=int(os.environ.get('PN','8'))
def digits(r,u0,u1,l,ds,n,NU,NV):          # digits of N (all levels in band l) and D = M - N at distance r
    u=u0+(np.arange(NU)+.5)/NU*(u1-u0); wd=np.clip(np.tan(u)**2/ds-l,0,1); L=int((r+2.4)/S3)+2; P=[(2*i+(j&1),j*S3) for j in range(-L,L+1) for i in range(-2*L,2*L+1)]; P=np.array([p for p in P if abs(np.hypot(*p)-r)<2.4]); v=(np.arange(NV)+.5)/NV
    if wd.sum()<=0: return None
    out=[]
    for lev in (0,1):
        F=np.zeros(n+1); W=0.
        for a,w in zip(u,wd):
            if w<=0: continue
            for s in ([1.] if lev==0 else 1+ds*(l+w*v)):
                q=s**.5; c=P+q*np.array([np.cos(a),np.sin(a)]); R=np.hypot(c[:,0],c[:,1]); k=(np.abs(R-r)<q)&(R+r>q); full=(R+r<=q).any(); W_=w/(1 if lev==0 else NV); W+=W_
                if full: continue
                f=np.arctan2(c[k,1],c[k,0]); h=np.arccos(np.clip((r*r+R[k]**2-s)/(2*r*R[k]),-1,1)); st=np.mod(f-h,2*np.pi); en=st+2*h; o=np.argsort(st); st,en=st[o],en[o]; iv=[]          # union of arcs, then the free part
                cur=None
                for x,y in zip(st,en):
                    if cur is None: cur=[x,y]
                    elif x<=cur[1]: cur[1]=max(cur[1],y)
                    else: iv.append(cur); cur=[x,y]
                if cur is None: F+=W_*np.arange(n+1); continue
                iv.append(cur); wrap=iv[-1][1]-2*np.pi; fr=[]; p=max(0,wrap)
                for x,y in iv:
                    if x>p: fr.append((p,x))
                    p=max(p,y)
                if p<2*np.pi: fr.append((p,2*np.pi))
                g=np.arange(n+1)
                for x,y in fr: F+=W_*(np.clip(g,x/(2*np.pi)*n,y/(2*np.pi)*n)-x/(2*np.pi)*n)
        out.append(np.diff(F)/W)
    return out[1],out[0]-out[1]
bad={'range':0,'jump':0,'sum':0}; cnt=0; tight=[]; EPS=.004; wv=[(0,)]*3
while time.time()-t0<SECS:
    n=int(rng.choice([64,128,256,512])); nu=int(rng.choice([8,16,32])); ns=int(rng.choice([1,1,2])); b=int(rng.integers(nu)); f=float(rng.choice([.5,1,2,4])); z=rng.random(); r=float(rng.choice([2,3.4641016,4,2*S3+2,1.4641016])+rng.normal()*.01) if z<.35 else float(10**rng.uniform(-1.5,1)) if z<.8 else float(rng.uniform(9,30))
    cr=cell(r,f*h0(r)); u0,u1=np.pi/6*b/nu,np.pi/6*(b+1)/nu; X,wt=strings(cr,u0,u1,n,ns=ns,K=(1,1),P=PN,DM=6); ls=np.where(wt>(1-1e-9 if os.environ.get('FULL') else 1e-12))[0]
    if not len(ls): continue
    l=int(rng.choice(ls)); p=rng.choice([0,1,.5,rng.random(),rng.random()]); x=cr[0]+p*(cr[1]-cr[0]); T1=digits(x,u0,u1,l,1/36/ns,n,48,32); T0=digits(x,u0,u1,l,1/36/ns,n,24,16); g=lambda s,i:X[s][i][l].numpy().astype(float)
    for i,(t,t_) in enumerate(((T1[1],T0[1]),(T1[0],T0[0]))):          # string slot 0 = D, 1 = N
        ep=EPS/4+1.5*np.abs(t-t_).max(); eS=EPS/4+1.5*np.abs(np.cumsum(t-t_)).max()
        if ep>.02 or eS>.03: continue
        cnt+=1; v=max((g('lo',i)-t).max(),(t-g('up',i)).max())-ep; j=(np.abs(np.roll(t,-1)-t)-g('gr',i)).max()-2*ep; e=t-(1-p)*g('m0',i)-p*g('m1',i); dl,rs=g('dl',i),g('rs',i)
        E=np.r_[0,np.cumsum(e)]; R=np.r_[0,np.cumsum(rs)]; D=np.r_[dl[-1],dl]          # E[j]-E[i] <= D[i]+D[j]+R[j]-R[i]
        s=-1e9
        for sg in (1,-1): a=sg*E-R-D; m=np.maximum.accumulate((-sg*E+R-D)); s=max(s,(a[1:]+m[:-1]).max())
        s-=2*eS; info=(round(r,5),f,n,nu,b,ns,l,'DN'[i],round(float(p),3))
        for k,(nm,y) in enumerate((('range',v),('jump',j),('sum',s))):
            if y>1e-6: bad[nm]+=1
            if y>wv[k][0]: wv[k]=(float(y),)+info
        tight.append((np.abs(E-E.mean()).max()/(dl.max()+rs.sum()+1e-9)))
print('seed %d: %d strings, violations %s; worst %s'%(seed,cnt,bad,wv))
