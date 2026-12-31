// tile.cpp: part C with fractional digits. The digit of a partner on a tile (rotation cell x direction bin x level band) is the MEAN of its indicator there.
// If one of the two partners is constant on the tile the product of the digits is exact; otherwise the error is <= min(ab,(1-a)(1-b)) <= sqrt(a(1-a)b(1-b)) (a product again).
// out[t][0] = loss with the minimum, [1] = loss with the product of roots, per triangle (3 centres), units 1e-4.
#include <cmath>
#include <vector>
#include <algorithm>
using namespace std; typedef float f; static const f S3=1.7320508075688772f;
static inline f inv(f X,f Y,f cu,f su){f b=rintf(Y/S3);Y-=b*S3;X-=b;X-=2*rintf(X/2);f m=0;
  #define T(dx,dy) {f p=X+(dx),q=Y+(dy);f d=2*(cu*p+su*q)/(p*p+q*q+1e-9f);m=d>m?d:m;}
  T(0,0)T(2,0)T(-2,0)T(1,S3)T(-1,S3)T(3,S3)T(-3,S3)T(1,-S3)T(-1,-S3)T(3,-S3)T(-3,-S3) return m;}
extern "C" void tiles(int m,const double*X,int nu,int na,int ns,int nl,const double*cD,const double*cDN,const double*cN,double*out){
  const int K=3; // K x K sample points per tile; levels exact
  #pragma omp parallel for schedule(dynamic)
  for(int t=0;t<m;t++){const double*p=X+6*t;double o0=0,o1=0;int L=nl*ns;vector<f> dg[2];for(auto&d:dg)d.resize((size_t)na*(L+1));vector<f> cc(na*K),ss(na*K),w(na*K);
    for(int i=0;i<na*K;i++){cc[i]=cos(2*M_PI*(i+.5)/(na*K));ss[i]=sin(2*M_PI*(i+.5)/(na*K));}
    for(int k=0;k<3;k++)for(int iu=0;iu<nu;iu++){double um=((iu+.5)/nu*2-1)*M_PI/6,hx=1/pow(cos(um),2);int c=0;
      for(int j=0;j<3;j++)if(j!=k){f x=p[2*j]-p[2*k],y=p[2*j+1]-p[2*k+1];auto&d=dg[c++];fill(d.begin(),d.end(),0.f);
        for(int q=0;q<K;q++){double u=((iu+(q+.5)/K)/nu*2-1)*M_PI/6;f cu=cos(u),su=sin(u);
          #pragma omp simd
          for(int i=0;i<na*K;i++)w[i]=inv(cc[i]*x-ss[i]*y,ss[i]*x+cc[i]*y,cu,su);
          for(int l=0;l<=L;l++){f*D=&d[(size_t)l*na];f s0=1+(l-1)/(36.f*ns),sc=36.f*ns;for(int i=0;i<na;i++){f z=0;for(int e=0;e<K;e++){f v=w[i*K+e];z+=l==0?(v<=1.f?1.f:0.f):min(1.f,max(0.f,((1.f/(v*v+1e-12f))-s0)*sc));}D[i]+=z/(K*K);}}}}
      for(int l=0;l<L;l++){double lo=1+l/(36.*ns),W=M_PI*min(max((hx-lo)*36.,0.),1./ns)/36/nu/na*1e4;if(W<=0)continue;int q=l/ns;const f*M0=&dg[0][0],*M1=&dg[1][0],*N0=&dg[0][(size_t)(l+1)*na],*N1=&dg[1][(size_t)(l+1)*na];
        f a=2*cD[q],b=cDN[q],g=-2*cN[q],z0=0,z1=0;
        #pragma omp simd reduction(+:z0,z1)
        for(int i=0;i<na;i++){f D0=max(0.f,M0[i]-N0[i]),D1=max(0.f,M1[i]-N1[i]),n0=N0[i],n1=N1[i];auto e=[](f a,f b){return min(a*b,(1-a)*(1-b));};auto r=[](f a){return sqrtf(max(0.f,a*(1-a)));};
          z0+=a*e(D0,D1)+b*(e(D0,n1)+e(n0,D1))+g*min(n0*(1-n1),n1*(1-n0));f r0=r(D0),r1=r(D1),s0=r(n0),s1=r(n1);z1+=a*r0*r1+b*(r0*s1+s0*r1)+g*s0*s1;}
        o0+=W*z0;o1+=W*z1;}}
    out[2*t]=o0;out[2*t+1]=o1;}}
