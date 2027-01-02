// tor.cpp: one- and two-partner functions on the torus with exact radial integrals.  weak functional: bands 0..2
// g(X,t)=min over c in X+L with c.u>0 of |c|^2/(2 c.u): the region of X in direction u is rho<g.  M=[g>=1], N(rho)=[rho<g]
#include <cmath>
#include <algorithm>
#include <omp.h>
#include <vector>
typedef double D; static const D S3=sqrt(3.0);
static inline D gg(D x,D y,D cx,D cy){            // returns g^2 clipped to [0,4]; reduce X near 0, then the lattice points around
  D b=std::round(y/S3); x-=b; y-=b*S3; x-=2*std::round(x/2); D best=2.0;    // g<=2 is enough (hexagon radius 1.1547)
  static const D ox[]={0,2,-2,1,-1,1,-1,3,-3,3,-3,0,0,4,-4,2,-2,2,-2}, oy[]={0,0,0,1,1,-1,-1,1,1,-1,-1,2,-2,0,0,2,2,-2,-2};
  for(int k=0;k<19;k++){ D a=x+ox[k],c=y+oy[k]*S3,p=a*cx+c*cy; if(p>0){ D v=(a*a+c*c)/(2*p); if(v<best) best=v; } }
  return best*best; }
extern "C" {
// Q: 3 rows (aM,bN of S; KDD,KDN,KNN), all to be multiplied by area*1e4
void gtab(int n,int nt,float*G){  // G[i][j][t], X=(2 i/n + j/n, S3 j/n), u at angle 2 pi (t+.5)/nt
#pragma omp parallel for collapse(2)
  for(int i=0;i<n;i++)for(int j=0;j<n;j++){ D x=2.0*i/n+(D)j/n,y=S3*j/n; for(int t=0;t<nt;t++){ D a=2*M_PI*(t+.5)/nt; G[((size_t)i*n+j)*nt+t]=gg(x,y,cos(a),sin(a)); } } }
static inline void rad(D a,D*h){ D m=fmod(a+M_PI/6,M_PI/3); if(m<0)m+=M_PI/3; m-=M_PI/6; D H=1/(cos(m)*cos(m)); for(int l=0;l<3;l++) h[l]=std::max(0.0,std::min(H,1+(l+1)/36.)-(1+l/36.)); }
void one(int n,int nt,const float*G,const D*aM,const D*bN,D*out){
  std::vector<D> h(3*nt); for(int t=0;t<nt;t++) rad(2*M_PI*(t+.5)/nt,&h[3*t]);
#pragma omp parallel for
  for(int p=0;p<n*n;p++){ D s=0; for(int t=0;t<nt;t++){ D g=G[(size_t)p*nt+t]; if(g<1) continue; for(int l=0;l<3;l++){ D L=h[3*t+l]; s+=aM[l]*L-bN[l]*std::min(L,std::max(0.0,g-(1+l/36.))); } } out[p]=s*.5*1e4*2*M_PI/nt; } }
static inline D pr(D g,D k,const D*h,const D*K){ if(g<1||k<1) return 0; D s=0; for(int l=0;l<3;l++){ D L=h[l],b=1+l/36.,n=std::min(L,std::max(0.0,g-b)),m=std::min(L,std::max(0.0,k-b)),lo=std::min(n,m),hi=std::max(n,m);
   s+=K[3*l+2]*lo+K[3*l+1]*(hi-lo)+K[3*l]*(L-hi); } return s; }
// pairs(X,w) for w=z(cos a,sin a), a=2 pi (k+.5)/na over k in [0,nk): out[k][i][j] = -(pair(x,w)+pair(x-w,-w)+pair(x,x-w)); parts: 3 arrays if parts
void pairs(int n,int nt,const float*G,D z,int na,int nk,const D*K,D*out,int parts){
  std::vector<D> h(3*nt),cx(nt),cy(nt); for(int t=0;t<nt;t++){ D a=2*M_PI*(t+.5)/nt; rad(a,&h[3*t]); cx[t]=cos(a); cy[t]=sin(a); }
#pragma omp parallel for collapse(2) schedule(dynamic,64)
  for(int k=0;k<nk;k++)for(int p=0;p<n*n;p++){ D a=2*M_PI*(k+.5)/na,wx=z*cos(a),wy=z*sin(a); int i=p/n,j=p%n; D x=2.0*i/n+(D)j/n-wx,y=S3*j/n-wy; D s0=0,s1=0,s2=0;
    for(int t=0;t<nt;t++){ D g=G[(size_t)p*nt+t]; D g2=gg(x,y,cx[t],cy[t]); if(g<1&&g2<1) continue; D gw=gg(wx,wy,cx[t],cy[t]),gm=gg(-wx,-wy,cx[t],cy[t]); const D*H=&h[3*t]; s0+=pr(g,gw,H,K); s1+=pr(g2,gm,H,K); s2+=pr(g,g2,H,K); }
    D c=-.5*1e4*2*M_PI/nt; if(parts){ size_t N=(size_t)nk*n*n,q=(size_t)k*n*n+p; out[q]=s0*c; out[N+q]=s1*c; out[2*N+q]=s2*c; } else out[(size_t)k*n*n+p]=(s0+s1+s2)*c; } }
}
