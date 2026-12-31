"""crit2.py SEED [s] : criterion of lean/Sigma15/Model.lean. End = phi +- h, phi = arg c, R = |c|, c = l + q u (tables per disk and box, for all distances), cos h = (r^2 + R^2 - q^2)/(2 r R).
One quadratic model of h serves both ends. Boxes of real strings, half of them in bands cut by the hexagon. Unit 1e-3 tile, n = 512. s: |sin h| <= s+ instead of 1. Sensitivity to R: |R - r cos h|."""
import sys,numpy as np; rng=np.random.default_rng(int(sys.argv[1]) if len(sys.argv)>1 else 0); S3=3**.5; SH=len(sys.argv)>2
h0=lambda r:max(2e-4,.0216*r) if r<.3 else min(.0054*r,.016); G=np.linspace(-1,1,5); X,Y,Z=np.meshgrid(G,G,G,indexing='ij'); I=np.eye(3)
def quad(f,e=.02):          # Taylor polynomial of degree 2 at the center
    b=f(0,0,0); d1=np.array([f(*v*e)-f(*-v*e) for v in I])/2/e; H=np.array([[(f(*(I[a]+I[c])*e)-f(*(I[a]-I[c])*e)-f(*(I[c]-I[a])*e)+f(*(-I[a]-I[c])*e))/4/e/e for c in range(3)] for a in range(3)]); return b,d1,H/2
def ev(m,x,y,z): b,d,H=m; P=np.stack([x,y,z]); return b+np.einsum('i,i...->...',d,P)+np.einsum('ij,i...,j...->...',H,P,P)
def nrm(m): b,d,H=m; return abs(d).sum(),abs(np.diag(H)).sum()+2*(abs(H[0,1])+abs(H[0,2])+abs(H[1,2]))
res={}
for far in (0,1):
    for hexa in (0,1):
        for dep in (0,1,2):
            out=[]; fail=0
            while len(out)+fail<400:
                r0=float(rng.uniform(9,40)) if far else float(10**rng.uniform(-.5,1)); rho=h0(r0)/2*rng.choice([.5,1,2]); nu=int(rng.choice([8,16,32])); hu=np.pi/12/nu/2**dep; u0=rng.uniform(hu,np.pi/6-hu); hv=.5/2**dep; v0=rng.uniform(hv,1-hv); b=rng.integers(12)
                w=lambda u:np.tan(u)**2*36-b; ws=[w(u0-hu),w(u0+hu)]
                if hexa and not(ws[0]>=0 and ws[1]<=1): continue
                if not hexa and ws[0]<1: continue
                sig=lambda x,y:1+(b+(w(u0+hu*x) if hexa else 1)*(v0+hv*y))/36
                L_=int((r0+3)/S3)+1; i,j=rng.integers(-2*L_,2*L_+1),rng.integers(-L_,L_+1); l=2*i+(j&1)+1j*S3*j
                if abs(l)==0 or abs(abs(l)-r0)>2.4: continue
                c=lambda x,y:l+np.sqrt(sig(x,y))*np.exp(1j*(u0+hu*x)); c0=c(0.,0.); q=lambda x,y,z:np.sqrt(sig(x,y)); R=lambda x,y,z:abs(c(x,y)); ph=lambda x,y,z:np.angle(c(x,y)/c0)
                gc=lambda x,y,z:((r0+rho*z)**2+R(x,y,0)**2-sig(x,y))/(2*(r0+rho*z)*R(x,y,0))
                if (gc(X,Y,Z)>=1).any(): continue
                h=lambda x,y,z:np.arccos(gc(x,y,z)); mh,mR,mq,mp=quad(h),quad(R),quad(q),quad(ph); tr=abs(h(X,Y,Z)-ev(mh,X,Y,Z)).max(); tp=abs(ph(X,Y,Z)-ev(mp,X,Y,Z)).max(); eR,eq=[1.05*abs(f(X,Y,Z)-ev(m,X,Y,Z)).max() for f,m in ((R,mR),(q,mq))]
                B1,B2=nrm(mh); R1,R2=nrm(mR); Q1,Q2=nrm(mq); hb=mh[0]; Rp=mR[0]+R1+R2; Qp=mq[0]+Q1+Q2; rp=r0+rho; h1,h2=B1+2*B2,2*B2; r1_,r2_=R1+2*R2,2*R2; q1,q2=Q1+2*Q2,2*Q2
                sp=min(1,np.sin(hb)+B1+B2) if SH else 1
                P0,P1,P2,P3=rp*Rp,rho*Rp+rp*r1_,2*rho*r1_+rp*r2_,3*rho*r2_
                T=3*(r1_*r2_+q1*q2)+P0*h1*(sp*h1*h1+3*h2)+3*P1*(h1*h1+sp*h2)+3*P2*h1*sp+P3; KR=abs(mR[0]-r0*np.cos(hb))+R1+R2+eR+rho+rp*sp*(B1+B2); res0=T/6+eR*KR+eq*(Qp+eq)
                S=r0*mR[0]*np.sin(hb); De=1.1*res0/S; ok=False
                for _ in range(12):
                    ga=(r0-rho)*(mR[0]-R1-R2)*(np.sin(hb)-(B1+B2+De))          # sin is 1-Lipschitz
                    if ga>0 and res0<=ga*De: ok=True; break
                    De*=1.3
                H=(mp[2]+mh[2]); dq=2*(abs(H[0,0])+abs(H[1,1]))/3+2*abs(H[0,1])
                if ok: out.append((tr,De,dq,tp))
                else: fail+=1
            o=np.array(out)*512/(2*np.pi)*1e3; md=lambda v:'%8.3f'%np.median(v); w_=o[:,1]+o[:,2]<50
            print('far ' if far else 'near','hex ' if hexa else 'full',dep,'fails %4.1f%%'%(100*fail/400),'dq',md(o[:,2]),' sampled h',md(o[:,0]),' phi',md(o[:,3]),' proved h',md(o[:,1]),' ratio med %5.1f'%np.median(o[:,1]/np.maximum(o[:,0],1e-6)),' proved>dq %4.1f%%'%(100*(o[:,1]>o[:,2]).mean()),' error proved/sampled %.2f'%((o[w_,1]+o[w_,2]).sum()/(1.3*o[w_,0]+o[w_,2]).sum()),'BAD' if (o[:,1]<o[:,0]*.999-1e-5).any() else '')
