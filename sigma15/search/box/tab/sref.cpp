// reference values of N, L (once), M and S by midpoint quadrature: ref NW NL r...
#include <cstdio>
#include <omp.h>
#include <cmath>
#include <vector>
#include <cstdlib>
#include <algorithm>
using namespace std; typedef double D;
int main(int c,char**v){ int nw=atoi(v[1]),nl=atoi(v[2]);
 D A[12]={1048404,1043376,905654},K[12]={172,3466,71461,483931,419430,419430,349525,349525,308154,299593,262144,262144};
 for(int q=3;q<c;q++){ D r=atof(v[q]); D N=0,L=0,M=0,C=0,Nsl=0; int J=ceil((r+2.4)/sqrt(3.))+1;
 vector<pair<D,D>> pts; for(int j=-J;j<=J;j++)for(int i=-2*J-2;i<=2*J+2;i++){D a=2*i+(j&1),b=j*sqrt(3.);D n=sqrt(a*a+b*b); if(fabs(n-r)<2.32||(n<2.32&&r<2.32))pts.push_back({a,b});}
 #pragma omp parallel for schedule(dynamic) reduction(+:N,L,M,C) num_threads(omp_get_max_threads())
 for(int i=0;i<nw;i++){ D w=(i+.5)/nw/3; vector<D> th(pts.size()),ps(pts.size());
  auto arcs=[&](D y1,D y2,bool lens,D&ov){ D s=0; ov=0; size_t m=0; for(auto&p:pts){D d1=p.first-y1,d2=p.second-y2,R=sqrt(d1*d1+d2*d2); D x=(r*r+R*R-y1*y1-y2*y2)/(2*r*R); if(R<1e-12)continue; if(x>=1)continue; D h=x<=-1?M_PI:acos(x); s+=h; if(lens){th[m]=h;ps[m++]=atan2(d2,d1);} }
   if(lens)for(size_t a=0;a<m;a++)for(size_t b=0;b<a;b++){D d=fabs(ps[a]-ps[b]); if(d>M_PI)d=2*M_PI-d; D t=min(min(2*th[a],2*th[b]),th[a]+th[b]-d); if(t>0)ov+=t; D t2=th[a]+th[b]-(2*M_PI-d); if(t2>0)ov+=t2;} return s;};
  // half sector 0<=y2<=y1/sqrt3 of the hexagon y1<=1 ... true coordinates y=(l, l*w*sqrt3) with w<=1/3
  D am=0,cm=0; for(int j=0;j<nl;j++){ D l=1-9./64*(j+.5)/nl; D n=l*l*(1+3*w*w); int b=floor(36*n+1e-12); if(b<36)continue; b=min(b-36,11); D wt=l*sqrt(3.)*9/64/nl/nw/3; D ov; D s=arcs(l,l*w*sqrt(3.),true,ov); D u=(A[b]+K[b])/1048576; N+=wt*u*s/M_PI; L+=wt*u*ov/2/M_PI; am+=wt*A[b]/1048576; C+=wt*K[b]/1048576; }
  D q=1/sqrt(1+3*w*w),ov; M+=am*arcs(q,q*w*sqrt(3.),false,ov)/M_PI; }
 D f=12e4; printf("%g N %.4f L %.4f M %.4f C %.4f S %.4f\n",r,N*f,L*f,M*f,C*f,(N-L-M-C)*f); }}
