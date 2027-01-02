// cellB.h: upper bound of b on a box: (sigma_c - b_l/w)_+ is convex in t, so the trapezoid rule is an upper bound; sup over the box at the two ends.
#pragma once
#include "cell6.h"
// upper bounds of int_I sum k_l h_l
static std::vector<D> TB;
static void mkTB(const D*k){ if(!TB.empty()) return; std::vector<D> T(2<<EL); for(long i=0;i<(1<<EL);i++){ D t0=i/3./(1<<EL),t1=(i+1)/3./(1<<EL),w0=1+3*t0*t0,w1=1+3*t1*t1,e=0; for(int l=0;l<3;l++) e+=k[l]*std::max(0.,std::min((1+(l+1)/36.)/w0,1.)-(1+l/36.)/w1); T[(1<<EL)+i]=e*(t1-t0); } for(long i=(1<<EL)-1;i>0;i--) T[i]=T[2*i]+T[2*i+1]; TB=T; }
struct ParB{ D k[3],h1,h2; int lmin,lmax; D tol,gp=.02; long ev; D S; bool cone; D k0,k1,ex; };
static void recB(ParB&C,int kk,int lev,long i,int mask,V2 c0){ C.ev++; long n=1l<<lev; D t0=i/(3.*n),t1=(i+1)/(3.*n),len=t1-t0; V2 v0=inv(kk,{1,t0}),v1=inv(kk,{1,t1}); D w0=1+3*t0*t0,w1=1+3*t1*t1,q=C.h1*C.h1+3*C.h2*C.h2,KL=KU*.5*len; int mk=0;
  auto rg=[&](D x,D y){ return C.h1*fabs(x)+3*C.h2*fabs(y); };
  D bd[3],full=0,mn[3]; for(int l=0;l<3;l++){ mn[l]=bd[l]=std::max(0.,std::min((1+(l+1)/36.)/w0,1.)-(1+l/36.)/w1); full+=C.k[l]*bd[l]; } if(full==0) return; D gap=0; bool any=false,un=false;
  for(int j=0;j<7;j++) if(mask>>j&1){ V2 p={c0.x+LX[j],c0.y+LY[j]};
    if(j==0&&C.cone){ auto al=[&](V2 v,D k_){ return v.x+3*v.y*k_; }; D a=std::min(std::min(al(v0,C.k0),al(v0,C.k1)),std::min(al(v1,C.k0),al(v1,C.k1))),b=std::max(std::max(al(v0,C.k0),al(v0,C.k1)),std::max(al(v1,C.k0),al(v1,C.k1))); if(2*a/sqrt(w1)>4/3.*C.ex) return; if(b>0){ mk|=1; un=true; } continue; }
    D N=nsq(p),a[2]={2*ip(v0,p),2*ip(v1,p)},s2[2]; V2 v[2]={v0,v1}; D H[2]={rg(v0.x,v0.y)*2,rg(v1.x,v1.y)*2}; if(a[0]+H[0]<=0&&a[1]+H[1]<=0) continue; { auto E=[&](V2 v_,D a_){ return N-a_-2*rg(p.x-v_.x,p.y-v_.y); }; if(E(v0,a[0])>=0&&E(v1,a[1])>=0) continue; } mk|=1<<j; if(a[0]<=2*H[0]||a[1]<=2*H[1]){ un=true; continue; } bool ok=true;
    for(int e=0;e<2;e++){ D sp=N/a[e]; if(sp>1.3){ sp=1.3; } D s=sp+(2*rg(p.x-sp*v[e].x,p.y-sp*v[e].y)+q)/(a[e]-H[e])*1.0001; if(N/a[e]>1.3) { ok=false; break; } s2[e]=s*s; }
    if(!ok){ un=true; continue; } if(s2[0]*w0<=1&&s2[1]*w1<=1) return; any=true;
    for(int l=0;l<3;l++){ D b=1+l/36.,u=.5*(std::max(0.,s2[0]-b/w0)+std::max(0.,s2[1]-b/w1)); mn[l]=std::min(mn[l],u); } gap=std::max(gap,fabs(s2[1]-s2[0])); }
  D S=0; for(int l=0;l<3;l++) S+=C.k[l]*mn[l]; S*=KL; D F=TB[n+i]*KU*.5; if(F<S) S=F; if(F<=C.tol||mk==0||lev>=C.lmax||S<=C.tol||(lev>=C.lmin&&!un&&any&&S<F&&gap<C.gp)){ C.S+=S; return; }
  recB(C,kk,lev+1,2*i,mk,c0); recB(C,kk,lev+1,2*i+1,mk,c0); }
static D cellB(ParB&C,D x,D y){ mkTB(C.k); C.S=0; C.ev=0; for(int k=0;k<12;k++) recB(C,k,0,0,127,{x,y}); return C.S; }
