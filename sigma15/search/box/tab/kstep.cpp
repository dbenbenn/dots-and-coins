// kstep.cpp : value and gradient of the kernels' part of Phi at many triangles (train3.py). g++ -O3 -march=native -ffast-math -fopenmp -shared -fPIC
#include <vector>
#include <cmath>
#include <cstring>
#include <omp.h>
typedef float f; const int S=40; // 33 modes, padded
extern "C" {
// M [W*W*S], one [3*B] = D0, D1, ln (already combined); ix [n*3] intervals of the sides, al [n*3]; cs [n*3*S] cosines of the angle opposite side k; corner k lies between the sides k+1, k+2. v [n]: added to
void kval(long n,int W,const f*M,const f*D0,const f*D1,const f*ln,f c1,const int*ix,const f*al,const f*cs,f*v){
 #pragma omp parallel for schedule(static)
 for(long t=0;t<n;t++){f o=0;const int*I=ix+3*t;const f*A=al+3*t;for(int k=0;k<3;k++){int i=I[k];f a=A[k],b=1-a;o+=b*b*D0[i]+2*a*b*D1[i]+a*a*D0[i+1]+b*ln[i]+a*ln[i+1];}o*=c1;
  for(int k=0;k<3;k++){int x=(k+1)%3,y=(k+2)%3;f ax=A[x],ay=A[y];const f*r=M+((long)(I[x]+1)*W+I[y]+1)*S,*r1=r+(long)W*S,*c=cs+(3*t+k)*S;f w0=(1-ax)*(1-ay),w1=ax*(1-ay),w2=(1-ax)*ay,w3=ax*ay,s=0;for(int m=0;m<S;m++)s+=(w0*r[m]+w1*r1[m]+w2*r[S+m]+w3*r1[S+m])*c[m];o+=2*s;}
  v[t]+=o;}}
// gradient of sum of w v : gM [W*W*S], gD0, gD1, gln [W] (overwritten); triangles with w = 0 are left out
void kgrad(long n,int W,const f*w,f c1,const int*ix,const f*al,const f*cs,f*gM,f*g1){
 int T=omp_get_max_threads();long N=(long)W*W*S;static std::vector<f> B;B.assign((size_t)T*(N+3*W),0);std::vector<long> L;for(long t=0;t<n;t++)if(w[t]>0)L.push_back(t);
 #pragma omp parallel
 {f*G=&B[(size_t)omp_get_thread_num()*(N+3*W)],*E=G+N;
  #pragma omp for schedule(static)
  for(long q=0;q<(long)L.size();q++){long t=L[q];const int*I=ix+3*t;const f*A=al+3*t;for(int k=0;k<3;k++){int i=I[k];f a=A[k],b=1-a,u=w[t]*c1;E[i]+=u*b*b;E[i+1]+=u*a*a;E[W+i]+=2*u*a*b;E[2*W+i]+=u*b;E[2*W+i+1]+=u*a;}
   for(int k=0;k<3;k++){int x=(k+1)%3,y=(k+2)%3;f ax=A[x],ay=A[y],u=2*w[t];f*r=G+((long)(I[x]+1)*W+I[y]+1)*S,*r1=r+(long)W*S;const f*c=cs+(3*t+k)*S;f w0=u*(1-ax)*(1-ay),w1=u*ax*(1-ay),w2=u*(1-ax)*ay,w3=u*ax*ay;for(int m=0;m<S;m++){r[m]+=w0*c[m];r[S+m]+=w2*c[m];}for(int m=0;m<S;m++){r1[m]+=w1*c[m];r1[S+m]+=w3*c[m];}}}
  #pragma omp for schedule(static)
  for(long j=0;j<N;j++){f s=0;for(int t=0;t<T;t++)s+=B[(size_t)t*(N+3*W)+j];gM[j]=s;}}
 for(int j=0;j<3*W;j++){f s=0;for(int t=0;t<T;t++)s+=B[(size_t)t*(N+3*W)+N+j];g1[j]=s;}}
}
