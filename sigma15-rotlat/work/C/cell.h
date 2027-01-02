// cell.h: value H(X,w) = -(pair(X,w)+pair(X-w,-w)+pair(X,X-w)) at a point, and an upper bound over a cell (box in X, polar box in w), by direction bins.
// floating point prototype; M by partial bins, N by sup over the cell in each bin
#pragma once
#include <cmath>
#include <algorithm>
#include <vector>
#include <cstring>
typedef double D; static const D S3=sqrt(3.0), PI=M_PI;
static D K[9]; // DD,DN,NN per band
struct Box{ D a1,a2,rz,tz,cr,sr; D s(D n1,D n2)const{ return fabs(n1)*a1+fabs(n2)*a2+fabs(n1*cr+n2*sr)*rz+fabs(-n1*sr+n2*cr)*tz; } };
struct Dirs{ int nt; std::vector<D> c,s,h; D du; Dirs(int nt_):nt(nt_),c(nt_),s(nt_),h(3*nt_),du(2*PI/nt_){ for(int t=0;t<nt;t++){ D a=du*(t+.5); c[t]=cos(a); s[t]=sin(a); D m=fmod(a+PI/6,PI/3)-PI/6,H=1/(cos(m)*cos(m)); for(int l=0;l<3;l++) h[3*t+l]=std::max(0.0,std::min(H,1+(l+1)/36.)-(1+l/36.)); } } };
// f[t]: fraction of the bin where M=1 surely; g[t]: upper bound of g^2 (clipped to 4/3)
static void prof(D x,D y,const Box&B,const Dirs&T,int binvar,float*f,float*g){
  D b=std::round(y/S3); x-=b; y-=b*S3; x-=2*std::round(x/2); D cx[24],cy[24]; int n=0;
  for(int j=-3;j<=3;j++)for(int i=-4;i<=4;i++){ D p=x+2*i+j,q=y+S3*j; if(p*p+q*q<2.6*2.6){ cx[n]=p; cy[n]=q; n++; } }
  for(int t=0;t<T.nt;t++){ f[t]=1; g[t]=4/3.f; }
  for(int k=0;k<n;k++){ D x=cx[k],y=cy[k],r2=x*x+y*y,r=sqrt(r2); D sm=B.s(1,1)+B.s(1,-1); 
    // bins with |c-u|<1+slack : c.u > (r2 - ...)/2
    D lim=(r2-3*sm-3*T.du)/2-.01-.17; // also g<1.1547: r2<2*1.1547*c.u
    D ca=std::min(lim,(r2)/2/1.1548-sm-T.du)/std::max(r,1e-9); if(ca>=1) continue; D w=ca<=-1?PI:acos(ca),a=atan2(y,x); int t0=(int)floor((a-w)/T.du)-1,t1=(int)ceil((a+w)/T.du)+1; if(t1-t0>=T.nt){t0=0;t1=T.nt-1;}
    for(int tt=t0;tt<=t1;tt++){ int t=tt%T.nt; if(t<0)t+=T.nt; D u=T.c[t],v=T.s[t],n1=x-u,n2=y-v,d=sqrt(n1*n1+n2*n2); 
      if(d>1e-12){ n1/=d;n2/=d; D e=d-B.s(n1,n2)-1; D sl=fabs(-n1*v+n2*u)*T.du; D fr=e>=sl/2?1:e<=-sl/2?0:.5+e/sl; if(fr<f[t]) f[t]=fr; } else f[t]=0;
      D p=x*u+y*v; D ps=p-B.s(u,v)-(binvar?r*T.du/2:0); if(ps>1e-12){ D rs=r+sm/2,G0=rs*rs/(2*ps); if(G0*G0<g[t]) g[t]=G0*G0; } if(p>.1){ D G=r2/(2*p); D g1=(x-G*u)/p,g2=(y-G*v)/p; D Gp=G+B.s(g1,g2); if(binvar) Gp+=fabs(G/p*(-x*v+y*u))*T.du/2; D q=Gp*Gp; if(q<g[t]) g[t]=q; } } } }
static inline D prK(D g,D k,const D*h){ D s=0; for(int l=0;l<3;l++){ D L=h[l]; if(L<=0) break; D b=1+l/36.,n=std::min(L,std::max(0.0,g-b)),m=std::min(L,std::max(0.0,k-b)),lo=std::min(n,m),hi=std::max(n,m); s+=K[3*l+2]*lo+K[3*l+1]*(hi-lo)+K[3*l]*(L-hi); } return s; }
static D pairs(const Dirs&T,const float*f,const float*g,const float*f2,const float*g2){ D s=0; for(int t=0;t<T.nt;t++){ D F=std::min(f[t],f2[t]); if(F<=0&&(g[t]<=1||g2[t]<=1)) continue; D v=prK(g[t],g2[t],&T.h[3*t]); s+=v>=0?F*v:v; } return -.5e4*T.du*s; }
