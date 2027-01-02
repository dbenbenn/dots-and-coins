// cell5.h: upper bound of H on a cell as an affine function of 4 scaled coordinates in [-1,1]^4. Algebraic version (no angles): six charts,
// direction v = (1,t) in PQ coordinates, |t| <= 1/3, after turning the partner by a multiple of 60 degrees; points y = s v, sigma = s^2, area = dsigma dt / 2.
#pragma once
#include <cmath>
#include <algorithm>
#include <vector>
#include <cstring>
typedef double D; static const D S3=sqrt(3.0), PI=M_PI; static D K[9]; static const D KU=5e3*sqrt(3.0);
struct Aff{ D c,g[4]; Aff():c(0){ g[0]=g[1]=g[2]=g[3]=0; } explicit Aff(D v):Aff(){ c=v; } D ext()const{ return fabs(g[0])+fabs(g[1])+fabs(g[2])+fabs(g[3]); } D sup()const{ return c+ext(); } D inf()const{ return c-ext(); }
  void add(const Aff&o,D k=1){ c+=k*o.c; for(int i=0;i<4;i++) g[i]+=k*o.g[i]; } };
struct V2{ D x,y; }; static inline D ip(V2 a,V2 b){ return a.x*b.x+3*a.y*b.y; }
static inline V2 rotm(V2 v){ return {(v.x+3*v.y)/2,(v.y-v.x)/2}; } // turn by -60 degrees
struct Part{ V2 p,J[4]; D rho; D zm,rh2; };             // position p + J delta + ball(rho) (true norm)
static inline D nrm(V2 n){ return sqrt(ip(n,n)); }
static inline D extv(const Part&P,V2 n){ D s=P.rho*nrm(n); for(int i=0;i<4;i++) s+=fabs(ip(n,P.J[i])); return s; }
static inline Aff lin(const Part&P,V2 n,D k){ Aff A; for(int i=0;i<4;i++) A.g[i]=k*ip(n,P.J[i]); return A; } // ball part apart
struct Bad{ Aff lo,hi; D clo,chi; V2 q; }; // the disc of q: bad set inside (lo,hi); G_q <= gam on [lo.inf,hi.sup]
struct Prof{ bool all; D k2; int m; Bad b[8]; int n; V2 q[12]; Part P; D D2; }; // one chart
static const D T3=1/3.;
static inline D W0(D t){ return 1+3*t*t; }
static inline D at3(D t){ return atan(S3*t)/S3; } // primitive of 1/w
// weights: Phi_a(G) = sum a_l clip(G-b_l,0,1/36)
static inline D Phi(const D*a,D G){ D s=0; for(int l=0;l<3;l++) s+=a[l]*std::min(1/36.,std::max(0.,G-(1+l/36.))); return s; }
// sigma of the disc k at t: affine upper bound
static Aff sig(const Prof&F,int k,D t){ if(k<0) return Aff(9.); V2 q=F.q[k],v{1,t}; D a=ip(q,v),am=a-extv(F.P,v); if(am<=1e-6) return Aff(9.); D tau=ip(q,q)/(2*a); V2 g{(q.x-tau)/a,(q.y-tau*t)/a}; Aff A=lin(F.P,g,1); D e=extv(F.P,g); D r=(F.D2+2*e*(a-am))/(2*am)+F.P.rho*nrm(g); for(int i=0;i<4;i++) A.g[i]*=2*tau; A.c=tau*tau+2*tau*r+(e+r)*(e+r); return A; }
static D k2w[3];
// |K2| N term on the possible bad arc of one disc: G_q <= gamma there (convex in t: the ends suffice)
// core of the bad arc: points clo <= chi of it with G <= 1 on the whole cell at both ends (hence between)
static D k2t(const Prof&F,Bad&B){ int k=0; while(F.q[k].x!=B.q.x||F.q[k].y!=B.q.y) k++; auto G=[&](D t){ return sig(F,k,t).sup()*W0(t); }; D L=std::max(B.lo.inf(),-T3),H=std::min(B.hi.sup(),T3); B.clo=L; B.chi=H; if(H<=L) return 0;
  for(int e=0;e<2;e++){ const Aff&E=e?B.hi:B.lo; D x=e?std::min(E.inf(),T3):std::max(E.sup(),-T3),st=std::max((e?H-x:x-L)*.1,1e-7); bool ok=false; for(int it=0;it<14;it++){ if(x<L||x>H) break; if(G(x)<=1){ ok=true; break; } x+=e?-st:st; st*=2; } if(!ok){ B.clo=L;B.chi=H; return Phi(k2w,std::min(4/3.,std::max(G(L),G(H))))*(H-L); } (e?B.chi:B.clo)=x; }
  return 0; }
static void chart(const Part&P0,Prof&F){ // P0 already turned
  F.P=P0; F.m=F.n=0; const Part&P=F.P; D y=std::round(P.p.y),x=std::round((P.p.x-y)/2); V2 p{P.p.x-2*x-y,P.p.y-y}; D d=P.rho; for(int i=0;i<4;i++) d+=nrm(P.J[i]); F.D2=d*d; F.all=false; F.k2=0;
  for(int j=-2;j<=2;j++)for(int i=-2;i<=2;i++){ V2 q{p.x+2*i+j,p.y+j}; D N=ip(q,q); if(N>6||q.x+fabs(q.y)<-.01-d) continue; // q.v > 0 somewhere on the chart
    D am=std::max(q.x+q.y,q.x-q.y); if(am<=0) continue; F.q[F.n++]=q; D r=sqrt(N); if(r-d>=2) continue;
    // roots of N sqrt(w) = 2 (q1 + 3 q2 t), with N lowered near the tangency
    if(r<4*d){ F.all=true; return; } D er=extv(P,q)/std::max(r,1e-9); if(r-er>=2) continue; D rt=std::min(std::min(r,2-.6*er),4-r-er*1.05); bool cst=false; Part Pz; const Part*PP=&P; V2 q0=q; { bool z0=P.zm>1.9&&2*x+y==2*i+j&&y==j; if(z0&&P.zm>=2-1e-11) continue; // the disc of the lattice point 0 of the partner w: |w| = z exactly
      if(r>1.8){ // second choice: |q+d| >= rl, and the direction moves with the tangential part only
        D rl=z0?P.zm:r-er; Pz=P; D et=0; for(int e=0;e<4;e++){ D ra=ip(q,P.J[e])/N; V2 tn{P.J[e].x-ra*q.x,P.J[e].y-ra*q.y}; Pz.J[e]=tn; et+=nrm(tn); } if(z0){ Pz.rho=P.rh2; Pz.J[3]={0,0}; et=nrm(Pz.J[2]); } else Pz.rho=P.rho+1.05*(er*et+et*et)/r; et+=Pz.rho; D zt=std::min(rl,2-64*et*et);
        D sA=sqrt(std::max(2-rt,0.))-.5*(r-rt)/sqrt(std::max(2-rt,1e-12)),sB=sqrt(2-zt); if(sB<sA){ D f=zt/r; Pz.p=q; for(int e=0;e<4;e++){ Pz.J[e].x*=f; Pz.J[e].y*=f; } q0={q.x*f,q.y*f}; rt=zt; PP=&Pz; } } }
    D Ne=rt*rt; Ne=std::max(Ne,1e-6); D cth=q.x/r,sth=S3*q.y/r; D cf=sqrt(Ne)/2,sf=sqrt(std::max(0.,1-cf*cf)); // direction angles theta -+ phi
    Bad B; B.q=q; bool all=false; for(int e=0;e<2;e++){ D c=cth*cf+(e?-1:1)*sth*sf,s=sth*cf+(e?1:-1)*cth*sf; // theta-phi (e=0), theta+phi (e=1)
      Aff A; if(c<.45){ A.c=e?(( s>0)?9:-9):((s<0)?-9:9); /* outside of the chart */ if(e&&s<=0) A.c=(c<0&&sth*1>0)?9:-9; if(!e&&s>=0) A.c=(c<0&&sth<0)?-9:9; }
      else { D t=s/c/S3; D w=sqrt(1+3*t*t),w1=3*t/w; V2 v{1,t}; D N_=cst?Ne:ip(q0,q0),k_=cst?0:1; D A0=N_*w-2*ip(q0,v),B0=N_*w1-6*q0.y; V2 G{2*(k_*w*q0.x-1),2*(k_*w*q0.y-t)},H{2*k_*w1*q0.x,2*(k_*w1*q0.y-1/1.)}; // f >= A0 + B0 x + G.d + x H.d , v'=(0,1)
        // bad (possible) set: x < T (e=1, B0>0), x > T (e=0, B0<0)
        D hH=extv(*PP,H); D X=.02; if((e?B0:-B0)<=hH*1.5) { A.c=e?9:-9; } else { for(int it=0;it<3;it++){ A=lin(*PP,G,-1/B0); D eta=(X*hH+PP->rho*nrm(G))/fabs(B0); A.c=t-A0/B0+(e?eta:-eta); X=std::max(fabs(A.sup()-t),fabs(A.inf()-t)); } } }
      (e?B.hi:B.lo)=A; }
    if(B.lo.inf()>=T3||B.hi.sup()<=-T3) continue; if(B.lo.c>-8&&B.hi.c<8){ Aff d=B.hi; d.add(B.lo,-1); D m=d.inf(); if(m<0){ B.lo.c+=m/2-1e-13; B.hi.c-=m/2-1e-13; } } F.b[F.m++]=B; } for(int b=0;b<F.m;b++) F.k2+=k2t(F,F.b[b]); }
// integral over [t0,t1] of L_l dt in sigma units: int (min(b_{l+1}/w,1)-b_l/w)+ dt
struct LT{ static const int N=1<<16; std::vector<D> t; LT():t(3*(N+1)){ D dx=T3/N; for(int i=0;i<N;i++){ D w=W0((i+.5)*dx); for(int l=0;l<3;l++) t[3*(i+1)+l]=t[3*i+l]+dx*std::max(0.,std::min((1+(l+1)/36.)/w,1.)-(1+l/36.)/w); } }
  void at(D b,D*o)const{ D s=b<0?-1:1,r=std::min(fabs(b)/T3,1.)*N; int i=std::min(N-1,(int)r); D f=r-i; for(int l=0;l<3;l++) o[l]=s*(t[3*i+l]*(1-f)+t[3*i+3+l]*f); } };
static const LT& lt(){ static LT x; return x; }
static inline int arg(const Prof&F,D t,D&s){ int k=-1; D b=1e9; for(int i=0;i<F.n;i++){ D a=F.q[i].x+3*F.q[i].y*t; if(a>1e-6){ D x=ip(F.q[i],F.q[i])/(2*a); if(x<b){ b=x;k=i; } } } s=b*b; return k; }
struct Opt{ D WB,tw; int NE; D tol; }; static Opt OP={.08,1.,3,.005}; static inline D clampN(D s,D w){ return std::max(0.,std::min(s,1.)-1/w); }
static thread_local long NBIN=0;
static D wa[3],wb[3],k0[3]; static void setw(){ for(int l=0;l<3;l++){ k0[l]=K[3*l]; k2w[l]=-K[3*l+2]; wa[l]=K[3*l]-K[3*l+1]; wb[l]=K[3*l+1]-K[3*l+2]; } }
// N term on a bin: weights a, s0,s1 affine bounds of sigma at the ends, full = value with N everywhere (in sigma units)
static Aff Nb(const Aff&s0,const Aff&s1,const D*a,const D*dl,D t0,D t1){ D full=0; for(int l=0;l<3;l++) full+=a[l]*dl[l]; D w0=std::min(W0(t0),W0(t1)),w1=std::max(W0(t0),W0(t1)); if(t0<0&&t1>0) w0=1; D lo=std::min(s0.inf()*w0,s1.inf()*w0),hi=std::max(s0.sup(),s1.sup())*w1; if(hi<=1) return Aff(0.); if(std::min(s0.c,s1.c)>=1) return Aff(full);
  D len=t1-t0,iw=at3(t1)-at3(t0); Aff M=s0; M.add(s1); Aff best(full); D bv=full; D cand[4]={a[0],a[1],a[2],(Phi(a,hi)-Phi(a,lo))/std::max(hi-lo,1e-12)}; D pt[6]={lo,hi,1,1+1/36.,1+2/36.,1+3/36.};
  for(D s:cand){ D t=-1e9; for(D q:pt) if(q>=lo&&q<=hi) t=std::max(t,Phi(a,q)-s*q); D c=s*len/2*M.c+t*iw; if(c<bv){ bv=c; best=Aff(0.); best.add(M,s*len/2); best.c+=t*iw; } } return best; }
static D vmaxb(const Prof&X,const Prof&Y,D t0,D t1,D*pk=0){ D s; D tm=.5*(t0+t1); int i=arg(X,tm,s),j=arg(Y,tm,s); D w1=std::max(W0(t0),W0(t1)),w0=(t0<0&&t1>0)?1:std::min(W0(t0),W0(t1)); // in sigma units: v = -K0 L + ...
  D gx=std::min(1/1.,std::max(sig(X,i,t0).sup(),sig(X,i,t1).sup())),gy=std::min(1.,std::max(sig(Y,j,t0).sup(),sig(Y,j,t1).sup())); D hi=std::max(gx,gy),lo=std::min(gx,gy); if(pk) *pk=Phi(k2w,lo*w1)/w0; return -Phi(k0,w0)/w1+Phi(wa,hi*w1)/w0+Phi(wb,lo*w1)/w0; }
struct End{ D t; Aff x,y; int i,j; }; // values at a point t
static Aff onebin(const Prof&X,const Prof&Y,D t0,D t1){ NBIN++; Aff R; D s,tm=.5*(t0+t1),l0[3],l1[3],dl[3]; lt().at(t0,l0); lt().at(t1,l1); for(int l=0;l<3;l++){ dl[l]=l1[l]-l0[l]; R.c-=k0[l]*dl[l]; }
  int i=arg(X,tm,s),j=arg(Y,tm,s); Aff x0=sig(X,i,t0),x1=sig(X,i,t1),y0=sig(Y,j,t0),y1=sig(Y,j,t1); Aff n1=Nb(x0,x1,wa,dl,t0,t1),n2=Nb(y0,y1,wb,dl,t0,t1),m1=Nb(x0,x1,wb,dl,t0,t1),m2=Nb(y0,y1,wa,dl,t0,t1); if(n1.c+n2.c<=m1.c+m2.c){ R.add(n1);R.add(n2); } else { R.add(m1);R.add(m2); } return R; }
static inline D vtrue(const Prof&X,const Prof&Y,D t){ D a,b; arg(X,t,a); arg(Y,t,b); D w=W0(t); a=std::min(a,1.)*w; b=std::min(b,1.)*w; return (Phi(wa,std::max(a,b))+Phi(wb,std::min(a,b)))/w; }
static void rbin(const Prof&X,const Prof&Y,D t0,D t1,D wmin,D f0,D f1,Aff&R){ D tm=.5*(t0+t1); Aff V=onebin(X,Y,t0,t1); D fm=vtrue(X,Y,tm); if(t1-t0>wmin){ D l0[3],l1[3]; lt().at(t0,l0); lt().at(t1,l1); D T=(f0+4*fm+f1)/6*(t1-t0); for(int l=0;l<3;l++) T-=k0[l]*(l1[l]-l0[l]);
    if((V.c-T)*KU>OP.tol){ rbin(X,Y,t0,tm,wmin,f0,fm,R); rbin(X,Y,tm,t1,wmin,fm,f1,R); return; } } R.add(V); }
static void bins(const Prof&X,const Prof&Y,D t0,D t1,D wmin,Aff&R){ int n=std::max(1,(int)ceil((t1-t0)/OP.WB)); for(int i=0;i<n;i++){ D a=t0+(t1-t0)*i/n,b=t0+(t1-t0)*(i+1)/n; rbin(X,Y,a,b,wmin,vtrue(X,Y,a),vtrue(X,Y,b),R); } }
static void piece(const Prof&X,const Prof&Y,Aff a,Aff b,D ca,D cb,Aff&R){ // integral of v over [a,b]; a,b may be constants +-1/3
  Aff len=b; len.add(a,-1); if(len.sup()<=0) return; D a0=a.inf(),a1=a.sup(),b0=b.inf(),b1=b.sup(); a0=std::max(a0,-T3); b1=std::min(b1,T3);
  a0=std::min(a0,std::max(ca,-T3)); b1=std::max(b1,std::min(cb,T3)); if(len.c<=0){ if(b1>a0){ D pk; vmaxb(X,Y,a0,b1,&pk); R.c+=pk*(b1-a0); } return; }
  D m0=a1,m1=b0; if(m0>=m1){ D v=0; int n=OP.NE; D V=-1e9,Q=0; for(int i=0;i<n;i++){ D pk,vm=vmaxb(X,Y,a0+(b1-a0)*i/n,a0+(b1-a0)*(i+1)/n,&pk); V=std::max(V,vm-pk); Q+=pk*(b1-a0)/n; } R.c+=Q; if(V<0) R.add(len,V); return; }
  for(int e=0;e<2;e++){ const Aff&E=e?b:a; D s0=e?std::max(E.inf(),-T3):a0,s1=e?b1:std::min(E.sup(),T3),wd=s1-s0; if(wd<=0) continue; int n=std::min(OP.NE,1+(int)(wd/.002)); D V[16],W[17]; for(int i=0;i<n;i++){ D pk; V[i]=e?vmaxb(X,Y,s1-wd*(i+1)/n,s1-wd*i/n,&pk):vmaxb(X,Y,s0+wd*i/n,s0+wd*(i+1)/n,&pk); V[i]-=pk; R.c+=pk*wd/n; }
    W[n]=0; for(int i=n-1;i>=0;i--) W[i]=W[i+1]+V[i]*wd/n; D bc=1e9,bs=0,bt=0,tc=e?s1-E.c:E.c-s0; for(int q=0;q<=n;q++){ D s=q<n?-V[q]:(W[n]-W[0])/wd,t=-1e9; for(int i=0;i<=n;i++) t=std::max(t,W[i]-s*wd*i/n); if(s*tc+t<bc){ bc=s*tc+t;bs=s;bt=t; } }
    R.c+=bt; if(e){ R.c+=bs*s1; R.add(E,-bs); } else { R.c-=bs*s0; R.add(E,bs); } }
  if(m1>m0) bins(X,Y,m0,m1,std::max(.5*OP.tw*((a1-a0)+(b1-b0)),1e-4),R); }
// one corner on one chart: gaps between the bad arcs of X and Y
static D k2one(const Prof&Y){ D S=0; const int n=16; for(int i=0;i<n;i++){ D t0=-T3+2*T3*i/n,t1=t0+2*T3/n,g=4/3.,s; if(!Y.all){ int j=arg(Y,.5*(t0+t1),s); g=std::max(sig(Y,j,t0).sup(),sig(Y,j,t1).sup()); } D w1=std::max(W0(t0),W0(t1)),w0=std::min(W0(t0),W0(t1)); S+=Phi(k2w,std::min(g,1.)*w1)/w0*(t1-t0); } return S; }
static void corner(const Prof&X,const Prof&Y,Aff&R){ if(X.all||Y.all){ R.c+=X.all?k2one(Y):k2one(X); return; } R.c+=X.k2+Y.k2; const Bad*B[16]; int m=0; for(int i=0;i<X.m;i++) B[m++]=&X.b[i]; for(int i=0;i<Y.m;i++) B[m++]=&Y.b[i];
  for(int k=-1;k<m;k++){ Aff a; if(k<0) a=Aff(-T3); else { a=B[k]->hi; if(a.c>=T3) continue; if(a.c<=-T3){ if(a.sup()<=-T3) continue; continue; } } // left end
    bool ok=true; for(int j=0;j<m&&ok;j++) if(j!=k&&(B[j]->lo.c<=a.c&&(B[j]->hi.c>a.c||(B[j]->hi.c==a.c&&j<k)))) ok=false; if(!ok) continue;
    Aff b(T3); int bj=-1; for(int j=0;j<m;j++) if(B[j]->lo.c>a.c&&B[j]->lo.c<b.c){ b=B[j]->lo; bj=j; } if(b.c<=a.c) continue;
    for(int j=0;j<m;j++){ if(B[j]->hi.c<=a.c&&j!=k){ Aff d=B[j]->hi; d.add(a,-1); D s=d.sup(); if(s>0) a.c+=s; } else if(B[j]->lo.c>=b.c&&j!=bj){ Aff d=b; d.add(B[j]->lo,-1); D s=d.sup(); if(s>0) b.c-=s; } }
    { D s=a.inf(); if(k>=0&&s<-T3) a.c+=-T3-s; s=b.sup(); if(bj>=0&&s>T3) b.c-=s-T3; }
    piece(X,Y,a,b,k<0?-T3:B[k]->chi,bj<0?T3:B[bj]->clo,R); } }
static Aff Hcell(D x,D y,D a,D z,D hx,D hy,D ha,D hz,int single,Aff*parts=0){ D c=cos(a),s=sin(a); Part X,W,Y; memset(&X,0,sizeof X); memset(&W,0,sizeof W); X.p={x,y/S3}; X.J[0]={hx,0}; X.J[1]={0,hy/S3}; W.p={z*c,z*s/S3}; W.J[2]={-z*s*ha,z*c*ha/S3}; W.J[3]={c*hz,s*hz/S3}; W.rho=.5*(z+hz)*ha*ha+ha*hz; W.zm=z-hz; W.rh2=.5*z*ha*ha; Y=W; Y.zm=0; Y.p={X.p.x-W.p.x,X.p.y-W.p.y}; for(int i=0;i<4;i++) Y.J[i]={X.J[i].x-W.J[i].x,X.J[i].y-W.J[i].y};
  static thread_local Prof FX[6],FW[6],FY[6]; auto fill=[](Part P,Prof*F){ for(int k=0;k<6;k++){ chart(P,F[k]); P.p=rotm(P.p); for(int i=0;i<4;i++) P.J[i]=rotm(P.J[i]); } }; fill(X,FX); fill(W,FW); if(!single) fill(Y,FY);
  Aff p[3]; for(int k=0;k<6;k++){ corner(FX[k],FW[k],p[0]); if(!single){ corner(FY[k],FW[(k+3)%6],p[1]); corner(FX[k],FY[k],p[2]); } } Aff R; for(int i=0;i<3;i++){ R.add(p[i],KU); if(parts){ parts[i]=Aff(); parts[i].add(p[i],KU); } } return R; }
