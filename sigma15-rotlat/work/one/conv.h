// conv.h: bounds of F_S and F_B on a box by convexity: values at the four corners, F(X) <= bilinear interpolation of them. Prototype of the Lean checker, in double.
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
static const int EL=14; static std::vector<D> ET,TB; static D bN[3],lam[3],kN[3],K1,K2;
static D hl(int l,D wa,D wb){ return std::max(0.,std::min((1+(l+1)/36.)/wa,1.)-(1+l/36.)/wb); }
static void setw(const D*w,const D*k){ for(int l=0;l<3;l++){ bN[l]=w[3+l]; lam[l]=w[3+l]-w[l]; kN[l]=k[l]; } K2=bN[2]; K1=bN[0]-bN[2];
  std::vector<D> T(2<<EL),U(2<<EL); for(long i=0;i<(1<<EL);i++){ D t0=i/3./(1<<EL),t1=(i+1)/3./(1<<EL),w0=1+3*t0*t0,w1=1+3*t1*t1,e=0,f=0; for(int l=0;l<3;l++) e+=lam[l]*hl(l,w1,w0),f+=kN[l]*hl(l,w0,w1); T[(1<<EL)+i]=e*(t1-t0); U[(1<<EL)+i]=f*(t1-t0); }
  for(long i=(1<<EL)-1;i>0;i--) T[i]=T[2*i]+T[2*i+1],U[i]=U[2*i]+U[2*i+1]; ET=T; TB=U; }
struct Cx{ D x,y,h1,h2,tol; int lmin,lmax; D tE=.01; long ev=0,ac[8]={0}; D ls[8]={0}; D S[4]={0}; };
static const int SX[]={-1,1,-1,1},SY[]={-1,-1,1,1};
static void recS(Cx&C,int k,int lev,long i,int mask){ C.ev++; long n=1l<<lev; D t0=i/(3.*n),t1=(i+1)/(3.*n),tm=.5*(t0+t1),len=t1-t0,KL=KU*.5*len; V2 v[2]={inv(k,{1,t0}),inv(k,{1,t1})}; D w0=1+3*t0*t0,w1=1+3*t1*t1,wm=1+3*tm*tm,r0=sqrt(w0),r1=sqrt(w1),q=C.h1*C.h1+3*C.h2*C.h2;
  D e[3][2]; for(int l=0;l<3;l++){ D b=l<2?1+(l+2)/36.:1.; bool fl=l<2&&b>=wm; for(int s=0;s<2;s++) e[l][s]=fl?1.:b*(1/wm-(s?1:-1)*3*tm*len/(wm*wm)); }
  D em=std::max(e[1][0],e[1][1]); D L[7][4][2],Lm[4][2]; for(int c=0;c<4;c++) Lm[c][0]=Lm[c][1]=9; int nu=0,iu=0,mk=0,rel=0; D sc=0;
  for(int j=0;j<7;j++) if(mask>>j&1){ V2 p={C.x+LX[j],C.y+LY[j]}; D N=nsq(p),a[2]={2*ip(v[0],p),2*ip(v[1],p)};
    { bool z=true; for(int s=0;s<2&&z;s++) for(int c=0;c<4&&z;c++){ V2 P={p.x+SX[c]*C.h1,p.y+SY[c]*C.h2}; if(2*ip(v[s],P)<=r1*nsq(P)) z=false; } if(z){ C.ac[0]++; return; } }
    D am=.5*(a[0]+a[1]),sb,A; if(am>=N){ sb=N/am; A=am*am/N; } else { sb=1; A=std::max(am,.7*N); } V2 y={p.x/A,p.y/A}; D W=nsq(y)/sb; bool irr=true,sure=true;
    for(int s=0;s<2;s++) for(int c=0;c<4;c++){ V2 P={p.x+SX[c]*C.h1,p.y+SY[c]*C.h2}; D z=4*ip(P,y)-4*W*ip(v[s],P)-sb*sb; L[j][c][s]=z; if(z<em) irr=false; if(z<e[2][s]) sure=false; }
    if(irr) continue; mk|=1<<j; rel++; if(am>0) sc=std::max(sc,fabs(a[1]-a[0])/am); if(!sure){ nu++; iu=j; } for(int s=0;s<2;s++) for(int c=0;c<4;c++) Lm[c][s]=std::min(Lm[c][s],L[j][c][s]); }
  if(!rel){ for(int c=0;c<4;c++) C.S[c]-=ET[n+i]*KU*.5; C.ac[1]++; return; }
  auto go=[&]{ recS(C,k,lev+1,2*i,mk); recS(C,k,lev+1,2*i+1,mk); }; if(lev<C.lmin) return go();
  auto Y=[&](int c,int s){ return K1*std::max(0.,e[0][s]-Lm[c][s])+K2*std::max(0.,e[1][s]-Lm[c][s]); };
  D cur=K2*(.3*sc*sc+.5*len*len); for(int l=0;l<2;l++){ D b=1+(l+2)/36.; if(w0<b&&b<w1) cur+=(l?K2:K1)*1.5*tm*len; }
  D kink=0; { D l0=9,l1=9,lm=9; for(int j=0;j<7;j++) if(mk>>j&1){ D x[2]; for(int s=0;s<2;s++) x[s]=.25*(L[j][0][s]+L[j][1][s]+L[j][2][s]+L[j][3][s]); l0=std::min(l0,x[0]); l1=std::min(l1,x[1]); lm=std::min(lm,.5*(x[0]+x[1])); }
    for(int l=0;l<2;l++) kink+=(l?K2:K1)*(.5*(std::max(0.,e[l][0]-l0)+std::max(0.,e[l][1]-l1))-std::max(0.,.5*(e[l][0]+e[l][1])-lm)); }
  D val[4],av=0; for(int c=0;c<4;c++) av+=.25*(val[c]=KL*.5*(Y(c,0)+Y(c,1)));
  if(nu==0){ if(lev<C.lmax&&(cur+kink)*KL>C.tol) return go(); for(int c=0;c<4;c++) C.S[c]+=val[c]-ET[n+i]*KU*.5; C.ac[2]++; C.ls[2]+=(cur+kink)*KL; return; }
  { // edge of M
    V2 p={C.x+LX[iu],C.y+LY[iu]}; D N=nsq(p),D0=r0*N-2*ip(v[0],p),D1=r1*N-2*ip(v[1],p),dl=D1-D0; if(fabs(dl)>1e-9*len){ D sg=dl>0?1:-1,u0=-D0/dl,rs=r0+u0*(r1-r0); V2 dv={v[1].x-v[0].x,v[1].y-v[0].y},vs={v[0].x+u0*dv.x,v[0].y+u0*dv.y}; V2 ta={-2*(rs*p.x-vs.x)/dl,-6*(rs*p.y-vs.y)/dl};
      D R=C.h1*fabs(ta.x)+C.h2*fabs(ta.y),dr=r1-r0,cd=2*(C.h1*fabs(p.x)+3*C.h2*fabs(p.y)),Q=rs*q+dr*R*(cd+q)+2*R*(C.h1*fabs(dv.x)+3*C.h2*fabs(dv.y)); D kp=1.1*Q/fabs(dl); u0-=sg*kp; // M in u>u* (sg=1) or u<u*
      if(dr*(N-cd)*sg-2*(sg*ip(dv,p))-2*(C.h1*fabs(dv.x)+3*C.h2*fabs(dv.y))>0){ D yb=0,ym=9; for(int c=0;c<4;c++) for(int s=0;s<2;s++) yb=std::max(yb,Y(c,s)),ym=std::min(ym,Y(c,s)); D v2[4],a2=0; for(int c=0;c<4;c++){ D u=u0+SX[c]*C.h1*ta.x+SY[c]*C.h2*ta.y; a2+=.25*(v2[c]=KL*yb*std::max(0.,sg>0?1-u:u)); }
        D exq=std::max(0.,std::max(0.,R-(sg>0?u0:1-u0))); D est=KL*((yb-ym)*.5+kp*yb+exq*yb*.5); bool best=a2<=av;
        if(best&&(est<=C.tol||(R>.12&&est<=C.tE)||lev>=C.lmax)){ for(int c=0;c<4;c++) C.S[c]+=v2[c]; C.ac[3]++; C.ls[3]+=est; return; } } } }
  if(lev<C.lmax&&av>C.tol) return go(); for(int c=0;c<4;c++) C.S[c]+=val[c]; C.ac[4]++; C.ls[4]+=av; }
static void recB(Cx&C,int k,int lev,long i,int mask){ C.ev++; long n=1l<<lev; D t0=i/(3.*n),t1=(i+1)/(3.*n),len=t1-t0,KL=KU*.5*len; V2 v[2]={inv(k,{1,t0}),inv(k,{1,t1})}; D w[2]={1+3*t0*t0,1+3*t1*t1};
  D full=TB[n+i]*KU*.5,best=full,bv[4]={full,full,full,full}; int mk=0,bj=-1; D err=0,lo=0; 
  for(int j=0;j<7;j++) if(mask>>j&1){ V2 p={C.x+LX[j],C.y+LY[j]}; D val[4],s=0; bool ok=true,far=true; D am=ip(v[0],p)+ip(v[1],p),N=nsq(p);
    for(int c=0;c<4;c++){ val[c]=0; V2 P={p.x+SX[c]*C.h1,p.y+SY[c]*C.h2}; for(int e=0;e<2;e++){ D a=2*ip(v[e],P),M=nsq(P); if(a<=.3*M){ ok=false; continue; } D si=M/a; si*=si; if(si<1.05) far=false; D pv=0; for(int l=0;l<3;l++){ val[c]+=KL*.5*(kN[l]-pv)*std::max(0.,si-(1+l/36.)/w[e]); pv=kN[l]; } } s+=.25*val[c]; }
    if(far) continue; mk|=1<<j; if(!ok) continue; if(s<best||bj<0&&s<=best){ best=s; bj=j; memcpy(bv,val,sizeof val); } }
  if(best<=1e-7){ C.ac[0]++; return; } if(lev>=C.lmin&&(best<=.01*C.tol||lev>=C.lmax||mk==0)){ for(int c=0;c<4;c++) C.S[c]+=bv[c]; C.ac[1]++; return; }
  if(lev>=C.lmin&&bj>=0){ // error of the trapezoid at the center: value at the middle
    V2 p={C.x+LX[bj],C.y+LY[bj]}; V2 vm={.5*(v[0].x+v[1].x),.5*(v[0].y+v[1].y)}; D tm=.5*(t0+t1),wm=1+3*tm*tm,pv=0,mi=0,mf=0,tr=.25*(bv[0]+bv[1]+bv[2]+bv[3]); D sm=9; for(int j=0;j<7;j++) if(mk>>j&1){ V2 p2={C.x+LX[j],C.y+LY[j]}; D a=2*ip(vm,p2); if(a>0) sm=std::min(sm,nsq(p2)*nsq(p2)/(a*a)); } sm=std::min(sm,std::min(1.,13/12./wm)); for(int l=0;l<3;l++){ mi+=KL*(kN[l]-pv)*std::max(0.,sm-(1+l/36.)/wm); pv=kN[l]; }
    if(tr-mi<=C.tol){ for(int c=0;c<4;c++) C.S[c]+=bv[c]; C.ac[2]++; C.ls[2]+=tr-mi; return; } }
  recB(C,k,lev+1,2*i,mk); recB(C,k,lev+1,2*i+1,mk); }
// direct sum
static void brute(D x,D y,long nt,D&S,D&B){ S=B=0; for(int k=0;k<12;k++) for(long i=0;i<nt;i++){ D t=(i+.5)/(3.*nt),w=1+3*t*t; V2 v=inv(k,{1,t}); D sm=1e9; bool M=true; for(int a=-3;a<=3;a++) for(int b=-3;b<=3;b++){ V2 p={x+2*a+b,y+b}; D al=2*ip(v,p),N=nsq(p); if(al>0){ sm=std::min(sm,N*N/(al*al)); if(al>sqrt(w)*N) M=false; } } if(!M) continue;
    for(int l=0;l<3;l++){ D lo=(1+l/36.)/w,hi=std::min(1.,(1+(l+1)/36.)/w); if(hi<=lo) continue; D nn=std::max(0.,std::min(hi,sm)-lo); S+=bN[l]*(hi-lo-nn)-lam[l]*(hi-lo); B+=kN[l]*nn; } } S*=KU*.5/(3.*nt); B*=KU*.5/(3.*nt); }
