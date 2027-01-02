// mean of H+ - H at random points: z, sizes
#include "cell.h"
#include <cstdio>
#include <random>
#include <omp.h>
extern "C" void setK(const D*k){ memcpy(K,k,sizeof K); }
// pts: n x 4 (x,y,psi,z); box half widths hx, hw (cartesian side of w), out n x 4: total and corners
extern "C" void hplus(int n,const D*p,int nt,D hx,D hr,D ht,int bv,D*out){ Dirs T(nt);
#pragma omp parallel
 { std::vector<float> f(4*nt),g(4*nt);
#pragma omp for schedule(dynamic,16)
 for(int i=0;i<n;i++){ D x=p[4*i],y=p[4*i+1],a=p[4*i+2],z=p[4*i+3],wx=z*cos(a),wy=z*sin(a),c=cos(a),s=sin(a); Box X{hx,hx,0,0,c,s},W{0,0,hr,ht,c,s},Y{hx,hx,hr,ht,c,s};
  prof(x,y,X,T,bv,&f[0],&g[0]); prof(wx,wy,W,T,bv,&f[nt],&g[nt]); prof(-wx,-wy,W,T,bv,&f[2*nt],&g[2*nt]); prof(x-wx,y-wy,Y,T,bv,&f[3*nt],&g[3*nt]);
  out[4*i+1]=pairs(T,&f[0],&g[0],&f[nt],&g[nt]); out[4*i+2]=pairs(T,&f[3*nt],&g[3*nt],&f[2*nt],&g[2*nt]); out[4*i+3]=pairs(T,&f[0],&g[0],&f[3*nt],&g[3*nt]); out[4*i]=out[4*i+1]+out[4*i+2]+out[4*i+3]; } } }
