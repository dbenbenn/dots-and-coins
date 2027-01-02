// cells.cpp: upper bounds of the one-partner functions s (weights aM,bN) and b (weights kN) over cells of X, PQ coordinates.
// X in [a,a+1]/Na x [b,b+1]/Nb.  Directions: twelve half sectors, v = g^-1 (1,t), t in [0,1/3]; point y = s v, area s ds dt, |y|^2 = s^2 w, w = 1+3t^2, s <= 1.
// A partner c = X + lattice point: y is outside of its half plane iff E = |c|^2 - 2 s ip(v,c) >= 0.
#include <cmath>
#include <algorithm>
#include <cstdint>
#include <vector>
#include <omp.h>
typedef double D;
static const D KU=1e4*sqrt(3.0);
struct Wt{ D aM[3],bN[3],kN[3]; };
struct V2{ D x,y; };
static const int LX[]={0,2,-2,1,-1,1,-1},LY[]={0,0,0,1,1,-1,-1};
static V2 inv(int k,V2 v){ // inverse of (refL?) rotL^k ; rotL x=((x+3y)/2,(y-x)/2); inverse=((x-3y)/2,(x+y)/2)
  if(k>=6) v.y=-v.y; for(int i=0;i<k%6;i++){ V2 u={(v.x-3*v.y)/2,(v.x+v.y)/2}; v=u; } return v; }
struct Ctx{ D mid=0; Wt w; D h1,h2; D tolS,tolB; int lmax; long cnt; };
struct Box{ D x,y; int n; int id[7]; };
static inline D ip(V2 a,V2 b){ return a.x*b.x+3*a.y*b.y; }
static inline D nsq(V2 a){ return a.x*a.x+3*a.y*a.y; }
// recursion over [t0,t1] ; list of partners c (centers)
static void rec(Ctx&C,int k,D t0,D t1,int lev,const V2*c,int n,D&S,D&B){
  C.cnt++; V2 v0=inv(k,{1,t0}),v1=inv(k,{1,t1}); D w0=1+3*t0*t0,w1=1+3*t1*t1,r1=sqrt(w1); D h1=C.h1,h2=C.h2;
  D slo=1,shi=1; bool M0=false; V2 cc[7]; int m=0; D smin0=1/w1; // smallest s^2 of interest
  for(int i=0;i<n;i++){ V2 p=c[i]; D N=nsq(p),a0=2*ip(v0,p),a1=2*ip(v1,p); auto Dd=[&](D s,V2 v){ return 2*(h1*fabs(p.x-s*v.x)+3*h2*fabs(p.y-s*v.y)); }; D H=std::max(h1*fabs(v0.x)+3*h2*fabs(v0.y),h1*fabs(v1.x)+3*h2*fabs(v1.y))*2;
    D q=h1*h1+3*h2*h2;
    // M=0: r1(N+..)-2ip<0 for all: max over box of r(|c|^2)-2ip(v,c) = r|c0|^2 - a + 2(h1|r c.x - v.x|+3h2|..|)+ r q
    auto bad=[&](V2 v,D a){ return r1*N-a+2*(h1*fabs(r1*p.x-v.x)+3*h2*fabs(r1*p.y-v.y))+r1*q<0; };
    if(bad(v0,a0)&&bad(v1,a1)){ M0=true; break; }
    auto ok=[&](D s){ return N-s*a0-Dd(s,v0)>=0&&N-s*a1-Dd(s,v1)>=0; };
    if(ok(1)) continue;   // never matters
    cc[m++]=p; D a=std::max(a0,a1); D s; if(a<=2*H) s=0; else { D sp=std::min(1.0,N/a); D d=std::max(Dd(sp,v0),Dd(sp,v1)); s=sp-d/(a-H)-1e-11; if(s<0) s=0; if(!ok(s)) s=0; }
    slo=std::min(slo,s);
    D am=std::min(a0,a1); if(am>2*H){ D sp=N/am; if(sp<2){ D d=std::max(Dd(sp,v0),Dd(sp,v1))+q; s=sp+d/(am-H)+1e-11; auto up=[&](V2 v,D a_){ return N-s*a_+Dd(s,v)+q<=0; }; if(up(v0,a0)&&up(v1,a1)) shi=std::min(shi,s); } } }
  if(M0) return; D dt=(t1-t0)*KU*.5; bool M1= slo*slo*w0>=1;
  D us=0,ub=0,gs=0,gb=0; D sl2=slo*slo,sh2=shi*shi;
  for(int l=0;l<3;l++){ D b0=1+l/36.,b1=1+(l+1)/36.; D e=std::min(b1/w0,1.0),el=std::min(b1/w1,1.0);
    D tail=std::max(0.0,e-std::max(b0/w1,sl2)); us+=C.w.bN[l]*tail; gs+=C.w.bN[l]*(tail-(M1?std::max(0.0,el-std::max(b0/w0,sh2)):0));
    D el_=std::max(0.0,el-b0/w0); if(M1) us-=(C.w.bN[l]-C.w.aM[l])*el_; 
    D nb=std::max(0.0,std::min(e,sh2)-b0/w1); ub+=C.w.kN[l]*nb; gb+=C.w.kN[l]*(nb-(M1?std::max(0.0,std::min(el,sl2)-b0/w0):0)); }
  if(us<=0&&ub<=0&&!M1) return;
  if(lev>=C.lmax || (lev>=2 && gs*dt<=C.tolS && gb*dt<=C.tolB)){ S+=(us-C.mid*gs)*dt; B+=(ub-C.mid*gb)*dt; return; }
  D tm=.5*(t0+t1); rec(C,k,t0,tm,lev+1,cc,m,S,B); rec(C,k,tm,t1,lev+1,cc,m,S,B); }
extern "C" long cell(D x,D y,D h1,D h2,const D*w,D tolS,D tolB,int lmax,D*o,D mid=0){ Ctx C; C.mid=mid; for(int l=0;l<3;l++){ C.w.aM[l]=w[l]; C.w.bN[l]=w[3+l]; C.w.kN[l]=w[6+l]; } C.h1=h1; C.h2=h2; C.tolS=tolS; C.tolB=tolB; C.lmax=lmax; C.cnt=0;
  // nearest lattice point
  D j=std::round(y),i=std::round((x-j)/2); x-=2*i+j; y-=j; D bx=x,by=y,bn=1e9; for(int k=0;k<7;k++){ D a=x+LX[k],b=y+LY[k],n=a*a+3*b*b; if(n<bn){ bn=n; bx=a; by=b; } }
  V2 c[7]; for(int k=0;k<7;k++) c[k]={bx+LX[k],by+LY[k]}; o[0]=o[1]=0; for(int k=0;k<12;k++) rec(C,k,0,1/3.,0,c,7,o[0],o[1]); return C.cnt; }
// all cells of [0,1]^2
extern "C" long grid(int Na,int Nb,const D*w,D tolS,D tolB,int lmax,float*S,float*B){ long T=0;
#pragma omp parallel for reduction(+:T) schedule(dynamic,4)
  for(int a=0;a<Na;a++) for(int b=0;b<Nb;b++){ D o[2]; T+=cell((a+.5)/Na,(b+.5)/Nb,.5/Na,.5/Nb,w,tolS,tolB,lmax,o); S[(size_t)a*Nb+b]=o[0]; B[(size_t)a*Nb+b]=o[1]; } return T; }
// boxes of half widths h1,h2 at the midpoints of the grid
extern "C" long gridp(int Na,int Nb,D h1,D h2,const D*w,D tolS,D tolB,int lmax,float*S,float*B){ long T=0;
#pragma omp parallel for reduction(+:T) schedule(dynamic,4)
  for(int a=0;a<Na;a++) for(int b=0;b<Nb;b++){ D o[2]; T+=cell((a+.5)/Na,(b+.5)/Nb,h1,h2,w,tolS,tolB,lmax,o,.5); S[(size_t)a*Nb+b]=o[0]; B[(size_t)a*Nb+b]=o[1]; } return T; }
