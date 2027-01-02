// cell8.h: the algorithm of the Lean checker (trapezoid rule for every piece), in double, with affine forms over the cube [-1,1]^4 (x1, x2, psi, z)
// a piece [p,q] of the direction u in [0,1], v = (1, u/3) turned: good for Ta < u < Tb, J <= L/2 there with a chord L; integral <= (Tb-Ta)(L(Ta)+L(Tb))/4
#pragma once
#include <cmath>
#include <algorithm>
#include <cstring>
typedef double D; static const D S3=sqrt(3.),KU3=1e4*S3/6; static D K8[9],WG8[2][3]; // K8: band by band K0,K1,K2; WG8: alpha, beta
struct TM{ D c,l[4],r; D L()const{ return fabs(l[0])+fabs(l[1])+fabs(l[2])+fabs(l[3])+r; } D hi()const{ return c+L(); } D lo()const{ return c-L(); } };
static inline TM cst(D c){ return {c,{0,0,0,0},0}; }
static inline TM operator+(const TM&a,const TM&b){ return {a.c+b.c,{a.l[0]+b.l[0],a.l[1]+b.l[1],a.l[2]+b.l[2],a.l[3]+b.l[3]},a.r+b.r}; }
static inline TM operator-(const TM&a,const TM&b){ return {a.c-b.c,{a.l[0]-b.l[0],a.l[1]-b.l[1],a.l[2]-b.l[2],a.l[3]-b.l[3]},a.r+b.r}; }
static inline TM operator*(D k,const TM&a){ return {k*a.c,{k*a.l[0],k*a.l[1],k*a.l[2],k*a.l[3]},fabs(k)*a.r}; }
static inline TM operator+(TM a,D k){ a.c+=k; return a; }
static inline TM operator*(const TM&a,const TM&b){ TM o; o.c=a.c*b.c; for(int i=0;i<4;i++) o.l[i]=a.c*b.l[i]+b.c*a.l[i]; o.r=fabs(a.c)*b.r+fabs(b.c)*a.r+a.L()*b.L(); return o; }
static inline TM sqr(const TM&a){ TM o; D L=a.L(); o.c=a.c*a.c+L*L/2; for(int i=0;i<4;i++) o.l[i]=2*a.c*a.l[i]; o.r=2*fabs(a.c)*a.r+L*L/2; return o; }
static inline TM divT(const TM&a,const TM&b){ TM o; o.c=a.c/b.c; for(int i=0;i<4;i++) o.l[i]=(a.l[i]-o.c*b.l[i])/b.c; o.r=0; TM e=a-o*b; o.r=std::max(fabs(e.hi()),fabs(e.lo()))/b.lo(); return o; }
static const int LX8[]={0,2,-2,1,-1,1,-1},LY8[]={0,0,0,1,1,-1,-1};
struct Dsc{ TM q1,q2,N; TM a[3],b[3]; bool nev,far; D ph,th; }; // forms of the three charts; angle of q and half angle of the cut (degrees/30)
struct Par{ Dsc d[7]; };
static inline D rhoU(D u){ return sqrt(1+u*u/3); }
static D Phi8(const D*a,D g){ D s=0; for(int l=0;l<3;l++) s+=a[l]*std::min(1/36.,std::max(0.,g-(1+l/36.))); return s; }
struct Opt8{ D tol; D wmin,wmax; D kt; }; static Opt8 O8={.005,1e-4,.125,1.3}; static long NP=0,NS=0,NF8[8];
// ---- partner
static void mkpar(Par&P,const TM&p1,const TM&p2,int z0,const TM*N0){ for(int j=0;j<7;j++){ Dsc&e=P.d[j]; e.q1=p1+(D)LX8[j]; e.q2=p2+(D)LY8[j]; D n=e.q1.c*e.q1.c+3*e.q2.c*e.q2.c; e.nev=(j==z0&&!N0); e.far=n>5.4; if(e.far) continue; e.N=(j==z0&&N0)?*N0:sqr(e.q1)+3*sqr(e.q2); if(e.N.lo()>=4) e.nev=true;
  e.a[0]=2*e.q1; e.b[0]=2*e.q2; e.a[1]=e.q1+3*e.q2; e.b[1]=e.q2-e.q1; e.a[2]=3*e.q2-e.q1; e.b[2]=(-1)*(e.q1+e.q2); e.ph=atan2(S3*e.q2.c,e.q1.c)*6/M_PI; D r=sqrt(n); e.th=r<2?acos(r/2)*6/M_PI:0; } }
struct Act{ const Dsc*d; int pt; TM a,b; D lo,hi; bool cut; }; // sector coordinates, u; lo=-1: cut from the left, hi=2: to the right
static D ang2u(D x){ return x<=0?-1e-9:x>=1?1+1e-9:S3*tan(x*M_PI/6); }
static int prof8(const Par&P,int k,int pt,Act*A){ int n=0; int i=k%3; D sa=(k%6<3)?1:-1,sb=(k<6)?sa:-sa; for(int j=0;j<7;j++){ const Dsc&e=P.d[j]; if(e.far) continue; D ac=sa*e.a[i].c,aL=e.a[i].L(),bc=sb*e.b[i].c,bL=e.b[i].L(),Nl=e.N.lo(); if(ac+aL<=0&&ac+bc+aL+bL<=0) continue; bool cut=!e.nev;
   if(cut){ const D rm=1/rhoU(.5); if(Nl*rm>=ac+aL&&Nl*rm*(1+.5/3)>=ac+bc+aL+bL) cut=false; if(cut&&e.N.c>3.8){ D v=ac>0?std::min(1.,std::max(0.,3*bc/ac)):(bc>0?1.:0.),r=1/rhoU(v); TM s=(v/3*r)*e.N-sb*e.b[i],f=r*e.N-sa*e.a[i]; if(f.lo()>=0&&(f+s).lo()>=0) cut=false; } } if(!cut&&e.N.c>1.03*std::max(ac,ac+bc)) continue;
   Act&c=A[n++]; c.cut=cut; c.d=&e; c.pt=pt; c.a=sa*e.a[i]; c.b=sb*e.b[i]; D ph=(k<6?e.ph:-e.ph); // chart k: direction turned by 60 k degrees; reflected charts: v turned by 60(k-6) of (1,-u/3)
   ph=(k<6)?e.ph-2*k:-(e.ph-2*(k-6)); while(ph>7) ph-=12; while(ph<-5) ph+=12; D l=ph-e.th,h=ph+e.th; c.lo=l<=0?-1:ang2u(l); c.hi=h>=1?2:ang2u(h); if(h<=0) c.hi=c.lo=-1; if(l>=1) c.lo=c.hi=2; if(!cut) c.lo=c.hi=-2; }
  return n; }
// ---- lines above the clipped sums
struct Ln{ D s,k; };
static Ln line(const D*a,D lo,D hi,D at){ D sec=(Phi8(a,hi)-Phi8(a,lo))/std::max(hi-lo,1e-6); int l=(int)floor((at-1)*36); D cd[2]={sec,at<1||l>2?0:a[l]},bv=1e9; Ln b{0,0}; int nc=(l==(int)floor((lo-1)*36)&&l==(int)floor((hi-1)*36))?1:2; for(int i=0;i<nc;i++){ D s=std::max(cd[nc==1?1:i],0.); D t=-1e9; for(D q:{lo,hi,1.,1+1/36.,1+2/36.,1+3/36.}) if(q>=lo&&q<=hi) t=std::max(t,Phi8(a,q)-s*q); D v=s*at+t; if(v<bv){ bv=v; b={s,t}; } } return b; }
static Ln lineS(const D*a,D lo,D hi,D at){ D sec=(Phi8(a,hi)-Phi8(a,lo))/std::max(hi-lo,1e-6); int l=(int)floor((at-1)*36); D cd[2]={sec,at<1||l>2?0:a[l]},bv=1e9; Ln b{0,0}; for(D s:cd){ D t=-1e9; for(D q:{lo,hi,1.,1+1/36.,1+2/36.,1+3/36.}) if(q>=lo&&q<=hi) t=std::max(t,Phi8(a,q)-s*q); D v=s*at+t; if(v<bv){ bv=v; b={s,t}; } } return b; } // slope of any sign
struct SP{ TM s; D lo,hi; bool ok; };
static SP Sat(const Act*d,D u){ SP o; o.ok=false; if(!d){ return o; } NS++; TM y=d->a+u*d->b; if(y.lo()<=.02*y.c||y.c<=.05) return o; o.s=sqr(divT(d->d->N,y)); o.lo=std::max(0.,o.s.lo()); o.hi=o.s.hi(); o.ok=o.hi<50; return o; }
static const Act* near8(const Act*A,int n,int pt,D u){ D b=1e9; const Act*o=0; for(int i=0;i<n;i++) if(A[i].pt==pt){ D y=A[i].a.c+u*A[i].b.c; if(y>1e-3){ D t=A[i].d->N.c/y; if(t<b){ b=t;o=A+i; } } } return b<1.03?o:0; } // nothing below 1.2: full term
struct Ends{ SP x,y; const Act*dx,*dy; D u; bool set; };
// chord of V on [p,q]: values at both ends
static bool chord(const Act*A,int n,D p,D q,TM&Lp,TM&Lq,Ends*cache){ NP++; D m=(p+q)/2,wp=1+p*p/3,wq=1+q*q/3,wm=1+m*m/3; const Act*dx=near8(A,n,0,m),*dy=near8(A,n,1,m); SP xp,xq,yp,yq;
  if(cache&&cache->set&&cache->u==p&&cache->dx==dx) xp=cache->x; else xp=Sat(dx,p); if(cache&&cache->set&&cache->u==p&&cache->dy==dy) yp=cache->y; else yp=Sat(dy,p); xq=Sat(dx,q); yq=Sat(dy,q); if(cache){ cache->set=true; cache->u=q; cache->dx=dx; cache->dy=dy; cache->x=xq; cache->y=yq; }
  bool fx=!(xp.ok&&xq.ok),fy=!(yp.ok&&yq.ok); D xl=0,xh=0,yl=0,yh=0,xm=99,ym=99; if(!fx){ xl=std::min(std::min(xp.lo,xq.lo),1.)*wp; xh=std::min(std::max(xp.hi,xq.hi),1.)*wq; xm=(xp.s.c+xq.s.c)/2*wm; if(xl>=wq) fx=true; } if(!fy){ yl=std::min(std::min(yp.lo,yq.lo),1.)*wp; yh=std::min(std::max(yp.hi,yq.hi),1.)*wq; ym=(yp.s.c+yq.s.c)/2*wm; }
  int sw=(xm>=ym)?0:1; // the larger one gets alpha
  Ln lx{0,0},ly{0,0}; D wt[3]; for(int l=0;l<3;l++) wt[l]=-K8[3*l]; if(!fx) lx=line(WG8[sw],xl,xh,xm); if(!fy) ly=line(WG8[1-sw],yl,yh,ym);
  // full term may be better
  if(!fx&&Phi8(WG8[sw],wm)<lx.s*xm+lx.k) fx=true; if(!fy&&Phi8(WG8[1-sw],wm)<ly.s*ym+ly.k) fy=true; if(fx){ lx={0,0}; for(int l=0;l<3;l++) wt[l]+=WG8[sw][l]; } if(fy){ ly={0,0}; for(int l=0;l<3;l++) wt[l]+=WG8[1-sw][l]; }
  Ln lw=lineS(wt,wp,wq,wm); D kp=lx.k+ly.k+lw.k,cv=std::max(kp,0.)*(q-p)*(q-p)/12; Lp=cst(lw.s+kp/wp+cv); Lq=cst(lw.s+kp/wq+cv); if(!fx&&lx.s){ Lp=Lp+lx.s*xp.s; Lq=Lq+lx.s*xq.s; } if(!fy&&ly.s){ Lp=Lp+ly.s*yp.s; Lq=Lq+ly.s*yq.s; } return true; }
static D V2w(D u){ D w=1+u*u/3,s=0; for(int l=0;l<3;l++) s-=K8[3*l+2]*std::max(0.,std::min((1+(l+1)/36.)/w,1.)-(1+l/36.)/w); return s; }
// piece without use of the good set: V <= max(0, .)
static void posp(TM&R,TM Lp,TM Lq,D h,D p,D q){ D v2=0; for(int l=0;l<3;l++) v2-=K8[3*l+2]/36.; D a=std::max(0.,Lp.hi()),b=std::max(0.,Lq.hi()); R.c+=h/2*std::min(a+b,2*v2); }
// ---- moving ends. Tangent line of F at v: F(u) >= N (1+v u/3)/rho(v) - a - u b
static TM Fat(const Act&d,D v,D&sl){ D r=1/rhoU(v); sl=0; return (r)*d.d->N-d.a; }
struct EndT{ TM T; bool ok,mov; };
// disc d good at all u on the side sd (+1: u >= T) of T ? returns the lower bound of the line at T; slope test
static D sideval(const Act&d,const TM&T,int sd,bool&sl){ D v=std::min(1.,std::max(0.,T.c)); D r=1/rhoU(v); TM s=(v/3*r)*d.d->N-d.b; sl=sd>0?s.lo()>=0:s.hi()<=0; TM f=r*d.d->N-d.a+s*T; return f.lo(); }
static bool onside(const Act&c,D gl,D gr){ return c.hi<=(gl+gr)/2; } // left of the gap
// end at the left (sd=+1) or right (sd=-1) of the gap; main disc m
static EndT mkend8(const Act*A,int n,int m,int sd,D gl,D gr){ EndT E; E.ok=true; E.mov=false; D edge=sd>0?0:1; if(m<0) E.T=cst(edge); else { const Act&d=A[m]; const TM&N0=d.d->N; D N=N0.c,r=sqrt(N),er=N0.L()/(2*r); D al=d.a.c,be=d.b.c,f=1; if(r>1.7){ D rt=std::min(std::min(r,2-.6*er),4-r-O8.kt*er); if(rt<r) f=rt/r; }
    D N1=N*f*f,a1=al*f,b1=be*f; // rho N1 = a1 + u b1
    D dd=N1*N1*(b1*b1+a1*a1/3-N1*N1/3),qa=N1*N1/3-b1*b1; if(dd<=0){ E.ok=false; return E; } dd=sqrt(dd); D u1,u2; if(fabs(qa)<1e-12) qa=1e-12; u1=(a1*b1+dd)/qa; u2=(a1*b1-dd)/qa; auto F=[&](D u){ return fabs(N1*rhoU(u)-a1-u*b1); }; auto Fp=[&](D u){ return N1*u/(3*rhoU(u))-b1; }; bool g1=F(u1)<1e-6&&Fp(u1)*sd>0,g2=F(u2)<1e-6&&Fp(u2)*sd>0; if(!g1&&!g2){ E.ok=false; return E; } D u=g1?u1:u2; if(g1&&g2&&fabs(u2-(sd>0?gl:gr))<fabs(u1-(sd>0?gl:gr))) u=u2; if(u<-1||u>2){ E.ok=false; return E; }
    D ro=rhoU(u),fp=Fp(u); // gradient of F at q1 = f q: dN1 = 2 q1.dq = f dN, da1 = f da? (da independent of q)
    TM g; for(int i=0;i<4;i++) g.l[i]=-(ro*f*N0.l[i]-(d.a.l[i]+u*d.b.l[i]))/fp; g.r=0; g.c=u-(ro*f*(N-N*f)*2-(al*(1-f)+u*be*(1-f)))/fp; if(g.L()>.4){ E.ok=false; return E; } E.T=g; E.mov=true; }
  for(int it=0;it<8;it++){ D sh=0; bool bad=false; for(int i=0;i<n;i++){ if(!A[i].cut) continue; bool lf=onside(A[i],gl,gr); if(lf!=(sd>0)) continue; bool sl; D v=sideval(A[i],E.T,sd,sl); if(v<0||!sl){ D u=std::min(1.,std::max(0.,E.T.c)); D fp=fabs(A[i].d->N.c*u/(3*rhoU(u))-A[i].b.c); D s=sl?-v/std::max(fp,.02)*(1.1+it)+1e-7:.01; if(!E.mov){ bad=true; sh=std::max(sh,s); } else sh=std::max(sh,s); } }
    if(sh==0&&!bad){ E.ok=true; return E; } E.T.c+=sd*sh; E.mov=true; } E.ok=false; return E; }
static TM clip8(TM T,int sd,D e){ // affine bound of max(T,e) (sd=1), min(T,e) (sd=-1)
  D lo=T.lo(),hi=T.hi(); if(sd>0){ if(lo>=e) return T; if(hi<=e) return cst(e); D m=(hi-e)/(hi-lo); T.c-=lo; return m*T+e; } if(hi<=e) return T; if(lo>=e) return cst(e); D m=(e-lo)/(hi-lo); T.c-=hi; return m*T+e; }
static D vtr(const Act*A,int n,D u){ D S[2]={1,1}; for(int i=0;i<n;i++){ D y=A[i].a.c+u*A[i].b.c; if(y>1e-3){ D t=A[i].d->N.c/y; S[A[i].pt]=std::min(S[A[i].pt],t*t); } } D w=1+u*u/3; D kk[3]={-K8[0],-K8[3],-K8[6]}; return (Phi8(kk,w)+Phi8(WG8[0],std::max(S[0],S[1])*w)+Phi8(WG8[1],std::min(S[0],S[1])*w))/w; }
static void trap(TM&R,const TM&Lp,const TM&Lq,D h){ R=R+(h/2)*(Lp+Lq); }
static void smooth8(const Act*A,int n,D p,D q,D f0,D f1,TM&R,Ends&c){ if(q-p<1e-12) return; D m=(p+q)/2,fm=vtr(A,n,m),h=q-p; Ends c0=c; TM a,b; chord(A,n,p,q,a,b,&c); D v=h/2*(a.c+b.c),t=h*std::min((f0+4*fm+f1)/6,(f0+2*fm+f1)/4); if((h>O8.wmax||(v-t)*KU3>O8.tol)&&h>=2*O8.wmin){ c=c0; smooth8(A,n,p,m,f0,fm,R,c); smooth8(A,n,m,q,fm,f1,R,c); return; } trap(R,a,b,h); }
static void gap8(const Act*A,int n,D p,D q,const TM*Ta,const TM*Tb,TM&R){ if(q-p<1e-12) return; TM a,b; chord(A,n,p,q,a,b,0); D h=q-p; TM ta=Ta?(1/h)*(*Ta+(-p)):cst(0),tb=Tb?(1/h)*(*Tb+(-p)):cst(1); TM d=b-a; if(a.hi()>0||b.hi()>0||(ta.hi()>1&&(a+ta*d).hi()>0)||(tb.lo()<0&&(a+tb*d).hi()>0)){ NF8[0]++; posp(R,a,b,h,p,q); return; } R=R+(h/2)*((tb-ta)*(2*a+d*(ta+tb))); }
static void zero8(const Act*A,int n,D p,D q,TM&R){ // everything bad; discs that cut
  D u=p; while(u<q-1e-12){ D best=u; for(int i=0;i<n;i++) if(A[i].lo<u&&A[i].hi>u){ TM f=rhoU(u)*A[i].d->N-A[i].a-u*A[i].b; if(f.hi()>=0) continue; D t=std::min(q,A[i].hi); for(int it=0;it<6&&t>best;it++){ TM g=rhoU(t)*A[i].d->N-A[i].a-t*A[i].b; if(g.hi()<0){ best=std::max(best,t); break; } D fp=std::max(fabs(A[i].d->N.c*t/(3*rhoU(t))-A[i].b.c),.02); t-=std::max(g.hi()/fp*1.05,1e-6); } }
    if(best<=u){ best=std::min(q,u+.01); D v2=std::max(V2w(u),V2w(best)); NF8[1]++; R.c+=(best-u)*v2*1.02; } u=best; } }
static D inner8(const Act&d,D u,int sd,D lim){ // from u in the direction -sd into the bad part, until the disc cuts for sure
  D t=u; for(int it=0;it<6;it++){ if(sd>0?t<=lim:t>=lim) return u; TM g=rhoU(t)*d.d->N-d.a-t*d.b; if(g.hi()<0) return t; D fp=std::max(fabs(d.d->N.c*t/(3*rhoU(t))-d.b.c),.02); t-=sd*std::max(g.hi()/fp*1.05,1e-6); } return u; }
static void corner8(const Par&X,const Par&Y,int k,TM&R){ Act A[14]; int n=prof8(X,k,0,A); n+=prof8(Y,k,1,A+n); D cur=0,pos=0; // cur: end of the bad part at the center
  int ma=-1; auto ext=[&](){ bool ch=true; while(ch){ ch=false; for(int i=0;i<n;i++) if(A[i].lo<=cur&&A[i].hi>cur){ cur=A[i].hi; ma=i; ch=true; } } }; ext(); 
  while(true){ if(cur>=1){ zero8(A,n,pos,1,R); return; } D gl=cur,gr=1; int mb=-1; for(int i=0;i<n;i++) if(A[i].lo>=gl&&A[i].lo<gr&&i!=ma&&A[i].hi>gl){ gr=A[i].lo; mb=i; }
    EndT ea=mkend8(A,n,ma,1,ma<0?0:gl,gr),eb=mkend8(A,n,mb,-1,gl,mb<0?1:gr); 
    if(!ea.ok||!eb.ok){ NF8[2]++; Ends c; c.set=false; zero8(A,n,pos,gl,R); D p=gl; while(p<gr-1e-12){ D q=std::min(gr,p+.05); TM a,b; chord(A,n,p,q,a,b,&c); posp(R,a,b,q-p,p,q); p=q; } pos=gr; }
    else { TM Ta=clip8(ea.T,1,pos),Tb=clip8(eb.T,-1,1); D p0=std::max(pos,Ta.lo()),p1=std::max(p0,Ta.hi()),r0=std::max(pos,Tb.lo()),r1=std::max(r0,Tb.hi()); if(ma>=0) p0=std::max(pos,inner8(A[ma],p0,1,pos)); if(mb>=0) r1=std::max(r0,inner8(A[mb],r1,-1,1)); bool ma_=p1>p0,mb_=r1>r0; 
      if(r0<=p1){ D q=std::min(1.,std::max(p0+1e-4,r1)); if(p0<q){ zero8(A,n,pos,p0,R); gap8(A,n,p0,q,&Ta,&Tb,R); pos=q; } }
      else { zero8(A,n,pos,p0,R); if(ma_) gap8(A,n,p0,p1,&Ta,0,R); Ends c; c.set=false; smooth8(A,n,p1,r0,vtr(A,n,p1),vtr(A,n,r0),R,c); if(mb_) gap8(A,n,r0,r1,0,&Tb,R); pos=r1; } }
    if(mb<0){ if(pos<1-1e-12) zero8(A,n,pos,1,R); return; } cur=A[mb].hi; ma=mb; ext(); } }
static void red8(D&x,D&y){ D bx=x,by=y,m=1e9; D yy=std::round(y); for(int j=(int)yy-1;j<=yy+1;j++){ D X=x-j; X-=2*std::round(X/2); D Y=y-j,N=X*X+3*Y*Y; if(N<m){ m=N;bx=X;by=Y; } } x=bx;y=by; }
static TM Hcell8(D x,D y,D a,D z,D hx,D hy,D ha,D hz,int single){ D c=cos(a),s=sin(a); D rho=.5*(z+hz)*ha*ha+ha*hz; TM X1{x,{hx,0,0,0},0},X2{y/S3,{0,hy/S3,0,0},0},W1{z*c,{0,0,-z*s*ha,c*hz},rho},W2{z*s/S3,{0,0,z*c*ha/S3,s*hz/S3},rho/S3}; TM Z{z,{0,0,0,hz},0},ZZ=sqr(Z);
  static thread_local Par PX,PW,PM,PY; auto mk=[&](Par&P,TM p1,TM p2,int sg){ D u=p1.c,v=p2.c,u0=u,v0=v; red8(u,v); int z0=-1; if(sg&&z>1.5) for(int k=0;k<7;k++) if(fabs(u+LX8[k]-u0)<1e-9&&fabs(v+LY8[k]-v0)<1e-9) z0=k; p1.c=u; p2.c=v; mkpar(P,p1,p2,z0,z-hz>=2-1e-12?0:&ZZ); };
  mk(PX,X1,X2,0); mk(PW,W1,W2,1); if(!single){ mk(PM,(-1)*W1,(-1)*W2,1); mk(PY,X1-W1,X2-W2,0); } TM R=cst(0); for(int k=0;k<12;k++){ corner8(PX,PW,k,R); if(!single){ corner8(PY,PM,k,R); corner8(PX,PY,k,R); } } return KU3*R; }
static void setK8(const D*k){ memcpy(K8,k,sizeof K8); for(int l=0;l<3;l++){ WG8[0][l]=K8[3*l]-K8[3*l+1]; WG8[1][l]=K8[3*l+1]-K8[3*l+2]; } }
