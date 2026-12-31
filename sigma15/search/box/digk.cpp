// digits of all distances for one direction bin: out[r][f][na], f = level 0 (M), then N on nl*ns bands; means over the tile (K x K points, bands exact)
#include <cmath>
#include <vector>
#include <algorithm>
#include <cstring>
using namespace std; typedef float f; static const f S3=1.7320508075688772f;
extern "C" void digitsk(int nr,const double*R,double u0,double u1,int na,int nb,double ds,int K,double kap,f*out){
  vector<f> cc(na*K),ss(na*K);for(int i=0;i<na*K;i++){cc[i]=cos(2*M_PI*(i+.5)/(na*K));ss[i]=sin(2*M_PI*(i+.5)/(na*K));}
  #pragma omp parallel for schedule(dynamic)
  for(int t=0;t<nr;t++){static thread_local vector<f> w;w.resize(na*K);f*d=out+(size_t)t*(nb+1)*na;memset(d,0,sizeof(f)*(nb+1)*na);f x=R[t];
    for(int q=0;q<K;q++){double u=u0+(u1-u0)*(q+.5)/K;f cu=cos(u),su=sin(u),ck=cos(kap*u),sk=sin(kap*u);
      #pragma omp simd
      for(int i=0;i<na*K;i++){f X=(cc[i]*ck-ss[i]*sk)*x,Y=(ss[i]*ck+cc[i]*sk)*x;f b=rintf(Y/S3);Y-=b*S3;X-=b;X-=2*rintf(X/2);f m=0;
        #define T(dx,dy) {f p=X+(dx),q=Y+(dy);f d=2*(cu*p+su*q)/(p*p+q*q+1e-9f);m=d>m?d:m;}
        T(0,0)T(2,0)T(-2,0)T(1,S3)T(-1,S3)T(3,S3)T(-3,S3)T(1,-S3)T(-1,-S3)T(3,-S3)T(-3,-S3) w[i]=m;}
      f z=1.f/(K*K);for(int l=0;l<=nb;l++){f*D=d+(size_t)l*na;f s0=1+(l-1)*ds,sc=1/ds;for(int i=0;i<na;i++){f a=0;for(int e=0;e<K;e++){f v=w[i*K+e];a+=l==0?(v<=1.f?1.f:0.f):min(1.f,max(0.f,(1.f/(v*v+1e-12f)-s0)*sc));}D[i]+=z*a;}}}}
}
