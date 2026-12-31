"""crit6.py SEED FAR [LEAN] : the whole chain as proved (Tables, hw_model, arc_ends): tables with their proved remainders, coefficients of h rounded to 2^-26, cos and sin to 2^-30 (tau 3e-9); the numbers of hw_model as in Lean (resid, third).
del in tiles (n = 512) against the sampled remainder of the end; share of the boxes where the check fails (a split is needed). LEAN: print the data of one box as a Lean example."""
import sys,numpy as np; sys.argv,A=sys.argv[:1]+['0'],sys.argv[1:]; import io,contextlib
src=open(__file__.replace('crit6','crit3')).read().split("for far in (0,1):")[0]; exec(src)
rng=np.random.default_rng(int(A[0])); far=int(A[1]); h0=lambda r:max(2e-4,.0216*r) if r<.3 else min(.0054*r,.016); g5=np.linspace(-1,1,5); X3,Y3,Z3=np.meshgrid(g5,g5,g5,indexing='ij'); I=np.eye(3); U=512/2/np.pi; rd=lambda v,k:np.round(np.array(v)*2**k)/2**k
def quad3(f,e=.02):
    b=f(0,0,0); d=[(f(*v*e)-f(*-v*e))/2/e for v in I]; H=[[(f(*(I[a]+I[c])*e)-f(*(I[a]-I[c])*e)-f(*(I[c]-I[a])*e)+f(*(-I[a]-I[c])*e))/4/e/e for c in range(3)] for a in range(3)]; return np.array([b,*d,H[0][0]/2,H[1][1]/2,H[2][2]/2,H[0][1],H[0][2],H[1][2]])   # b x y z xx yy zz xy xz yz
def check(R,q,h,r,p,c,s,tau,eR,eq,sp1=True):
    Rb,Rx,Ry,Rxx,Ryy,Rxy=R; qb,qx,qy,qxx,qyy,qxy=q; hb,hx,hy,hz,hxx,hyy,hzz,hxy,hxz,hyz=h
    E=[(r*r+Rb*Rb-qb*qb)/2-r*Rb*c,(Rb-r*c)*Rx-qb*qx+r*Rb*s*hx,(Rb-r*c)*Ry-qb*qy+r*Rb*s*hy,p*(r-Rb*c)+r*Rb*s*hz,(Rx**2-qx**2)/2+(Rb-r*c)*Rxx-qb*qxx+r*s*Rx*hx+r*Rb*(s*hxx+c*hx*hx/2),(Ry**2-qy**2)/2+(Rb-r*c)*Ryy-qb*qyy+r*s*Ry*hy+r*Rb*(s*hyy+c*hy*hy/2),p*p/2+p*Rb*s*hz+r*Rb*(s*hzz+c*hz*hz/2),
       Rx*Ry-qx*qy+(Rb-r*c)*Rxy-qb*qxy+r*s*(Rx*hy+Ry*hx)+r*Rb*(s*hxy+c*hx*hy),p*(Rb*s*hx-Rx*c)+r*s*Rx*hz+r*Rb*(s*hxz+c*hx*hz),p*(Rb*s*hy-Ry*c)+r*s*Ry*hz+r*Rb*(s*hyz+c*hy*hz)]
    B1,B2,K1,K2=abs(Rx)+abs(Ry),abs(Rxx)+abs(Ryy)+abs(Rxy),abs(qx)+abs(qy),abs(qxx)+abs(qyy)+abs(qxy); A1=abs(hx)+abs(hy)+abs(hz); A2=sum(map(abs,(hxx,hyy,hzz,hxy,hxz,hyz))); sp=min(1,s+A1+A2); rp=r+p; Rp=Rb+B1+B2
    T=3*((B1+2*B2)*2*B2+(K1+2*K2)*2*K2)+rp*Rp*(A1+2*A2)*(sp*(A1+2*A2)**2+6*A2)+3*(p*Rp+rp*(B1+2*B2))*((A1+2*A2)**2+sp*2*A2)+3*(2*p*(B1+2*B2)+rp*2*B2)*(A1+2*A2)*sp+6*p*B2
    parts=[sum(map(abs,E)),T/6,eR*(abs(Rb-r*c)+B1+B2+eR+p+rp*(A1+A2)*sp),eq*(qb+K1+K2+eq),rp*(Rp+eR)*tau]; res=sum(parts); d=res/(r*Rb*max(s,1e-9))
    for _ in range(14):
        ga=(r-p)*(Rb-B1-B2-eR)*(s-tau-A1-A2-d)
        if ga>0 and res<=ga*d: return d,parts,(ga,sp,A1,A2,B1,B2,K1,K2)
        d*=1.25
    return None,parts,None
if __name__=='__main__':
  for hexa in (0,1):
    for dep in (0,1,2):
        o=[];P=[];fail=0
        while len(o)+fail<300:
            r0=float(rng.uniform(9,40)) if far else float(10**rng.uniform(-.5,1)); p=h0(r0)/2; nu=int(rng.choice([8,16,32])); hu=np.pi/12/nu/2**dep; u0=rng.uniform(hu,np.pi/6-hu); hv=.5/2**dep; v0=rng.uniform(hv,1-hv); b=int(rng.integers(12)); w=lambda u:np.tan(u)**2*36-b
            if hexa and not(w(u0-hu)>=0 and w(u0+hu)<=1) or not hexa and w(u0-hu)<1: continue
            L_=int((r0+3)/S3)+1; i,j=rng.integers(-2*L_,2*L_+1),rng.integers(-L_,L_+1); l=2*i+(j&1)+1j*S3*j
            if abs(l)==0 or abs(abs(l)-r0)>2.4: continue
            sg,q,R,f,c0=tables(l,u0,hu,v0,hv,b,hexa); sf=lambda x,y:1+(b+(w(u0+hu*x) if hexa else 1)*(v0+hv*y))/36; cf=lambda x,y:l+np.sqrt(sf(x,y))*np.exp(1j*(u0+hu*x)); gf=lambda x,y,z:((r0+p*z)**2+abs(cf(x,y))**2-sf(x,y))/(2*(r0+p*z)*abs(cf(x,y)))
            if (gf(X3,Y3,Z3)>=1).any(): continue
            hf=lambda x,y,z:np.arccos(gf(x,y,z)); h=quad3(hf); hr=rd(h,26); r_,p_=float(rd(r0,20)),float(rd(p,20)); qq,RR=rd(q.c,30),rd(R.c,30); c,s=rd([np.cos(hr[0])*(1-2e-9),np.sin(hr[0])*(1-2e-9)],30); eR,eq=R.e+1e-8,q.e+1e-8
            gf2=lambda x,y,z:((r_+p_*z)**2+abs(cf(x,y))**2-sf(x,y))/(2*(r_+p_*z)*abs(cf(x,y))); hf2=lambda x,y,z:np.arccos(gf2(x,y,z)); h=rd(quad3(hf2),26); c,s=rd([np.cos(h[0])*(1-2e-9),np.sin(h[0])*(1-2e-9)],30)
            d,parts,ex=check(RR,qq,h,r_,p_,float(c),float(s),4e-9,eR,eq)
            if d is None: fail+=1; continue
            hv_=h[0]+h[1]*X3+h[2]*Y3+h[3]*Z3+h[4]*X3**2+h[5]*Y3**2+h[6]*Z3**2+h[7]*X3*Y3+h[8]*X3*Z3+h[9]*Y3*Z3; t=abs(hf2(X3,Y3,Z3)-hv_).max(); tp=abs(np.angle(cf(X3,Y3)/c0)-f.ev(X3,Y3)).max(); dq=2*(abs(h[4]+f.c[3])+abs(h[5]+f.c[4]))/3+abs(h[7]+f.c[5])
            o.append((t*U,d*U,(t+tp)*U,(d+f.e)*U,dq*U)); P.append(np.array(parts)/sum(parts))
            if len(A)>2 and not hexa and dep==1: print(repr((RR.tolist(),qq.tolist(),h.tolist(),r_,p_,float(c),float(s),eR,eq,d,ex))); sys.exit()
        o=np.array(o); m=lambda v:'%8.4f'%np.median(v); print('far ' if far else 'near','hex ' if hexa else 'full',dep,'fails %4.1f%%'%(fail/3),' h: sampled',m(o[:,0]),'proved',m(o[:,1]),' end: sampled',m(o[:,2]),'proved del',m(o[:,3]),' dq',m(o[:,4]),' sum(dq+del)/sum(dq+1.3 sampled) %.2f'%((o[:,3]+o[:,4]).sum()/(1.3*o[:,2]+o[:,4]).sum()),' shares: hints %.2f h''' "'''" ' %.2f R %.2f q %.2f trig %.2f'%tuple(np.mean(P,0)),'BAD' if (o[:,1]<o[:,0]).any() else '')
