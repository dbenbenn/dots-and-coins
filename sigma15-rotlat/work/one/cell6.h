// cell6.h: the algorithm of the Lean checker, in double. Upper bound A + X d1 + Y d2 of s on a box (or on a thin cone at the lattice point 0).
#include <cmath>
#include <algorithm>
#include <vector>
#include <cstring>
#include <omp.h>
typedef double D; static const D KU=1e4*sqrt(3.0);
struct V2{ D x,y; };
static const int LX[]={0,2,-2,1,-1,1,-1},LY[]={0,0,0,1,1,-1,-1};
static V2 inv(int k,V2 v){ if(k>=6) v.y=-v.y; for(int i=0;i<k%6;i++){ V2 u={(v.x-3*v.y)/2,(v.x+v.y)/2}; v=u; } return v; }
static inline D ip(V2 a,V2 b){ return a.x*b.x+3*a.y*b.y; }
static inline D nsq(V2 a){ return a.x*a.x+3*a.y*a.y; }
static const int EL=16; static std::vector<D> ET;
struct Par{ D bN[3],lam[3],K1,K2; D h1,h2,tolX; int lmin,lmax,lJ,opt; D tI=.05; long ev,acc[6]; D ls[6]; D A,X,Y; bool cone; D k0,k1,ex; };
static inline D rg(const Par&C,D x,D y){ return C.h1*fabs(x)+3*C.h2*fabs(y); }
// sigma_c(x,t) >= S0 + g.d + (dS/2 + dg.d/2) u, u in [-1,1] from t0 to t1
struct Sg{ D S0; V2 g; D dS; V2 dg; D sc; };
static bool sgm(V2 p,V2 v0,V2 v1,Sg&o){ D a0=2*ip(v0,p),a1=2*ip(v1,p),am=.5*(a0+a1),N=nsq(p); if(am<=1e-4) return false; D sb=std::min(1.,N/am); V2 y={sb*p.x/am,sb*p.y/am}; D W2=nsq(y)/sb;
  o.S0=4*ip(p,y)-2*am*W2-sb*sb; o.g={4*y.x-2*W2*(v0.x+v1.x),4*y.y-2*W2*(v0.y+v1.y)}; o.dS=-2*W2*(a1-a0); o.dg={-4*W2*(v1.x-v0.x),-4*W2*(v1.y-v0.y)}; o.sc=(a1-a0)/am; return true; }
static bool ival(Par&C,int k,int lev,long i,int&mask,V2 c0){
  C.ev++; long n=1l<<lev; D t0=i/(3.*n),t1=(i+1)/(3.*n),tm=.5*(t0+t1),len=t1-t0; V2 v0=inv(k,{1,t0}),v1=inv(k,{1,t1}); D w0=1+3*t0*t0,w1=1+3*t1*t1,wm=1+3*tm*tm,r1=sqrt(w1),r0=sqrt(w0),q=C.h1*C.h1+3*C.h2*C.h2; long id=n+i;
  int nu=0,iu=0,m=0,mk=0; D sE=std::min(1.,sqrt(13/12./w0));
  for(int j=0;j<7;j++) if(mask>>j&1){ V2 p={c0.x+LX[j],c0.y+LY[j]};
    if(j==0&&C.cone){ auto al=[&](V2 v,D k_){ return v.x+3*v.y*k_; };
      D a=std::min(std::min(al(v0,C.k0),al(v0,C.k1)),std::min(al(v1,C.k0),al(v1,C.k1))),b=std::max(std::max(al(v0,C.k0),al(v0,C.k1)),std::max(al(v1,C.k0),al(v1,C.k1)));
      if(2*a/r1>4/3.*C.ex) return true; if(b<=0) continue; nu++; iu=j; mk|=1; m++; continue; }
    D N=nsq(p),a0=2*ip(v0,p),a1=2*ip(v1,p); auto E=[&](D s,V2 v,D a,D sg){ return N-s*a+sg*2*rg(C,p.x-s*v.x,p.y-s*v.y); };
    if(E(1/r1,v0,a0,1)+q<0&&E(1/r1,v1,a1,1)+q<0) return true;
    if(E(sE,v0,a0,-1)>=0&&E(sE,v1,a1,-1)>=0) continue;
    mk|=1<<j; m++; if(!(E(1/r0,v0,a0,-1)>=0&&E(1/r0,v1,a1,-1)>=0)){ nu++; iu=j; } }
  mask=mk; D KL=KU*.5*len,full=0;
  if(nu){ for(int l=0;l<3;l++) full+=C.bN[l]*std::max(0.,std::min((1+(l+1)/36.)/w0,1.)-(1+l/36.)/w1); if(full==0) return true; full*=KL; if(full<=C.tolX){ C.A+=full; C.ls[0]+=full/2; C.acc[0]++; return true; } }
  else if(m==0){ C.A-=ET[id]*KU*.5; C.acc[2]++; return true; }
  if(lev<C.lmin) return false;
  D kk[2]={C.K1,C.K2},e[2],es[2]; for(int l=0;l<2;l++){ D b=(1+(l+2)/36.)/wm; e[l]=std::min(b,1.); es[l]=b<1?b*6*tm/wm*len:0; } // e(u) = e - es u/2
  Sg s[7]; int js=-1; bool good=nu<2&&!(C.cone&&iu==0&&nu); D ot=0; if(good){ for(int j=0;j<7&&good;j++) if(mk>>j&1){ if(!sgm({c0.x+LX[j],c0.y+LY[j]},v0,v1,s[j])) good=false; else if(js<0||s[j].S0<s[js].S0) js=j; } if(nu) js=iu; }
  if(good){ for(int j=0;j<7;j++) if((mk>>j&1)&&j!=js) ot=std::max(ot,-(s[j].S0-s[js].S0)+rg(C,s[j].g.x-s[js].g.x,s[j].g.y-s[js].g.y)+.5*fabs(s[j].dS-s[js].dS)+.5*rg(C,s[j].dg.x-s[js].dg.x,s[j].dg.y-s[js].dg.y));
    Sg&S=s[js]; D R0=rg(C,S.g.x,S.g.y),Rd=.5*rg(C,S.dg.x,S.dg.y),cur=C.K2*(.3*S.sc*S.sc+.5*len*len); for(int l=0;l<2;l++){ D b=1+(l+2)/36.; if(w0<b&&b<w1) cur+=kk[l]*1.5*tm*len; }
    if(!nu){ D a=0,x=0,y=0,exc=cur; for(int l=0;l<2;l++){ D u=e[l]-S.S0,sp=R0+Rd+.5*fabs(S.dS+es[l]); if(u+sp+ot<=0) continue; if(u>0){ D sh=std::max(ot,sp-u); a+=kk[l]*(u+sh); x-=kk[l]*S.g.x; y-=3*kk[l]*S.g.y; exc+=kk[l]*sh; } else { a+=kk[l]*(u+sp+ot); exc+=kk[l]*(u+sp+ot); } }
      if(exc*KL<=C.tolX||lev>=C.lmax){ C.A+=a*KL-ET[id]*KU*.5; C.X+=x*KL; C.Y+=y*KL; C.acc[1]++; C.ls[1]+=exc*KL; return true; } return false; }
    V2 p={c0.x+LX[js],c0.y+LY[js]}; D N=nsq(p); D D0=r0*N-2*ip(v0,p),D1=r1*N-2*ip(v1,p); D A1=r1; V2 v=v1; D dl=D1-D0,rr=r1-r0,sg=1; if(dl<0){ sg=-1; dl=-dl; D1=D0; A1=r0; v=v0; }  // M lies at the end E = t1 (sg=1) or t0
    V2 b={2*sg*((r1-r0)*p.x-(v1.x-v0.x)),2*sg*((r1-r0)*p.y-(v1.y-v0.y))}, mm={2*(A1*p.x-v.x),2*(A1*p.y-v.y)}; D bh=rg(C,b.x,b.y)+fabs(rr)*q;
    if(dl>2*bh){ D z=D1/dl; V2 g={(mm.x-z*b.x)/dl,(mm.y-z*b.y)/dl}; D R=rg(C,g.x,g.y),kp=(R*bh+(A1+fabs(z*rr))*q)/(dl-bh)*1.01+1e-9; D sh=std::max(0.,R-z-kp),L=z+kp+sh,ov=std::max(0.,z+R-1);
      V2 hg={-(S.g.x+sg*S.dg.x/2),-(S.g.y+sg*S.dg.y/2)}; D Ry=rg(C,hg.x,hg.y),ax=0,X=0,Y=0,er=cur,irr=0;
      for(int l=0;l<2;l++){ D y0=e[l]-S.S0-sg*(es[l]+S.dS)/2+ot,s_=std::max(0.,sg*(es[l]+S.dS)+2*Rd),sy=std::max(0.,Ry-y0); y0+=sy; D cy=y0+s_*L; ax+=kk[l]*(y0*L+Ry*R+s_*(L*L+R*R)/2); X+=kk[l]*(cy*g.x+L*hg.x); Y+=3*kk[l]*(cy*g.y+L*hg.y); er+=kk[l]*(Ry*R+s_*R*R/2+kp*cy+(sy+ot)*L); irr+=kk[l]*(sh*cy+ov*(y0+s_)); }
      if((er*KL<=C.tolX&&(irr*KL<=C.tolX||(irr*KL<C.tI&&2*R>=std::max(ov,sh))))||(lev>=C.lmax&&ax*KL<full)){ C.A+=ax*KL; C.X+=X*KL; C.Y+=Y*KL; C.acc[3]++; C.ls[3]+=(er+irr)*KL; return true; } } }
  if(lev<C.lmax) return false;
  C.A+=nu?full:(full=0,[&]{ D f=0; for(int l=0;l<3;l++) f+=C.bN[l]*std::max(0.,std::min((1+(l+1)/36.)/w0,1.)-(1+l/36.)/w1); return f*KL; }()); C.ls[4]+=full; C.acc[4]++; return true; }
static void rec4(Par&C,int k,int lev,long i,int mask,V2 c){ int m=mask; if(ival(C,k,lev,i,m,c)) return; rec4(C,k,lev+1,2*i,m,c); rec4(C,k,lev+1,2*i+1,m,c); }
static void cell4(Par&C,D x,D y){ C.A=C.X=C.Y=0; for(int k=0;k<12;k++) rec4(C,k,0,0,127,{x,y}); }  // x in the triangle
static void setw(Par&C,const D*w){ for(int l=0;l<3;l++){ C.bN[l]=w[3+l]; C.lam[l]=w[3+l]-w[l]; } C.K2=C.bN[2]; C.K1=C.bN[0]-C.bN[2]; C.ev=0; C.cone=false; memset(C.acc,0,sizeof C.acc); memset(C.ls,0,sizeof C.ls);
  if(ET.empty()){ std::vector<D> T(2<<EL); for(long i=0;i<(1<<EL);i++){ D t0=i/3./(1<<EL),t1=(i+1)/3./(1<<EL),w0=1+3*t0*t0,w1=1+3*t1*t1,e=0; for(int l=0;l<3;l++) e+=C.lam[l]*std::max(0.,std::min((1+(l+1)/36.)/w1,1.)-(1+l/36.)/w0); T[(1<<EL)+i]=e*(t1-t0); } for(long i=(1<<EL)-1;i>0;i--) T[i]=T[2*i]+T[2*i+1]; ET=T; } }
