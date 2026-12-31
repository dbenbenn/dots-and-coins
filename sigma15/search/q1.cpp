// q1.cpp: the same energies with the pair averages bounded by one-distance averages.
// table e[r][h]: h over H = 2L columns (M and N of each level); pair coefficient list: for i != j around k: sum_h2 neg * min + pos * max(0, e+e'-W)
#include <cmath>
#include <vector>
#include <random>
#include <cstring>
#include <algorithm>
using namespace std; typedef float f; static int NR,L; static f RES; static vector<f> E,Wt;
extern "C" void setup1(int nr,int l,f res,const f*e,const f*w){NR=nr;L=l;RES=res;E.assign(e,e+nr*2*l);Wt.assign(w,w+l);}
static inline void look(f r,f*o){f u=min(r*RES,(f)(NR-2));int i=(int)u;f a=u-i;const f*p=&E[i*2*L],*q=p+2*L;
  #pragma omp simd
  for(int h=0;h<2*L;h++)o[h]=p[h]*(1-a)+q[h]*a;}
// features per level: [1,M,N, MM+,MN+,NN+, MM-,MN-,NN-]; + = lower bound (for coefficients >= 0), - = upper bound
extern "C" void feat1(int m,int n,const double*X,double*out){
  #pragma omp parallel for schedule(dynamic)
  for(int t=0;t<m;t++){const double*p=X+2*n*t;double*o=out+(size_t)t*L*9;memset(o,0,L*72);vector<f> v(n*2*L);
    for(int k=0;k<n;k++){for(int j=0;j<n;j++)if(j!=k)look(hypot(p[2*j]-p[2*k],p[2*j+1]-p[2*k+1]),&v[j*2*L]);
      for(int l=0;l<L;l++){double*q=o+9*l;f W=Wt[l];q[0]+=W;for(int j=0;j<n;j++)if(j!=k){f a=v[j*2*L+l],b=v[j*2*L+L+l];q[1]+=a;q[2]+=b;for(int s=3;s<9;s+=3){q[s]+=a;q[s+1]+=b;q[s+2]+=b;}
        for(int i=0;i<n;i++)if(i!=k&&i!=j){f c=v[i*2*L+l],d=v[i*2*L+L+l];q[3]+=max(0.f,a+c-W);q[4]+=max(0.f,a+d-W);q[5]+=max(0.f,b+d-W);q[6]+=min(a,c);q[7]+=min(a,d);q[8]+=min(b,d);}}}}}
}
// features per level: [1,M,N, MM+,MN+,NN+, MM-,MN-,NN-]; + = lower bound (for coefficients >= 0), - = upper bound
extern "C" void feat1n(int m,int n,const double*X,double*out,f R0){
  #pragma omp parallel for schedule(dynamic)
  for(int t=0;t<m;t++){const double*p=X+2*n*t;double*o=out+(size_t)t*L*9;memset(o,0,L*72);vector<f> v(n*2*L),rr(n);
    for(int k=0;k<n;k++){for(int j=0;j<n;j++)rr[j]=hypot(p[2*j]-p[2*k],p[2*j+1]-p[2*k+1]);for(int j=0;j<n;j++)if(j!=k)look(hypot(p[2*j]-p[2*k],p[2*j+1]-p[2*k+1]),&v[j*2*L]);
      for(int l=0;l<L;l++){double*q=o+9*l;f W=Wt[l];q[0]+=W;for(int j=0;j<n;j++)if(j!=k){f a=v[j*2*L+l],b=v[j*2*L+L+l];q[1]+=a;q[2]+=b;if(rr[j]>R0)for(int s=3;s<9;s+=3){q[s]+=a;q[s+1]+=b;q[s+2]+=b;}
        for(int i=0;i<n;i++)if(i!=k&&i!=j&&(rr[i]>R0||rr[j]>R0)){f c=v[i*2*L+l],d=v[i*2*L+L+l];q[3]+=max(0.f,a+c-W);q[4]+=max(0.f,a+d-W);q[5]+=max(0.f,b+d-W);q[6]+=min(a,c);q[7]+=min(a,d);q[8]+=min(b,d);}}}}}
}
struct Q{vector<f> s0,sM,sN,p[3],g[3];};
static f pr(const Q&q,const f*x,const f*y){f e=0;const f*W=Wt.data();
  #pragma omp simd reduction(+:e)
  for(int l=0;l<L;l++){f a=x[l],b=x[L+l],c=y[l],d=y[L+l],w=W[l];
    e+=2*(q.p[0][l]*max(0.f,a+c-w)-q.g[0][l]*min(a,c)+q.p[2][l]*max(0.f,b+d-w)-q.g[2][l]*min(b,d))+q.p[1][l]*(max(0.f,a+d-w)+max(0.f,c+b-w))-q.g[1][l]*(min(a,d)+min(c,b));}return e;}
static f sg(const Q&q,const f*x){f e=0;
  #pragma omp simd reduction(+:e)
  for(int l=0;l<L;l++)e+=q.sM[l]*x[l]+q.sN[l]*x[L+l];return e;}
extern "C" void anneal1(int m,int n,double*X,double*eo,const f*c,int steps,f t0,f t1,f R,int seed){
  Q q;q.s0.resize(L);q.sM=q.sN=q.s0;for(int i=0;i<3;i++)q.p[i]=q.g[i]=q.s0;
  for(int l=0;l<L;l++){const f*a=c+9*l;for(int i=0;i<3;i++){q.p[i][l]=a[3+i];q.g[i][l]=-a[6+i];}q.sM[l]=a[1]+a[3]+a[6];q.sN[l]=a[2]+a[4]+a[5]+a[7]+a[8];}
  #pragma omp parallel for schedule(dynamic)
  for(int t=0;t<m;t++){mt19937 g(seed*1000003+t);auto U=[&]{return (g()>>8)*(1.f/16777216);};int H=2*L;vector<f> p(2*n),bp,v(n*n*H,0.f),nv(n*H);for(int i=0;i<2*n;i++)p[i]=X[2*n*t+i];
    double cur=0;for(int k=0;k<n;k++){for(int j=0;j<n;j++)if(j!=k)look(hypotf(p[2*j]-p[2*k],p[2*j+1]-p[2*k+1]),&v[(k*n+j)*H]);for(int j=0;j<n;j++)if(j!=k){cur+=sg(q,&v[(k*n+j)*H]);for(int i=0;i<j;i++)if(i!=k)cur+=pr(q,&v[(k*n+j)*H],&v[(k*n+i)*H]);}}
    double best=cur;bp=p;
    for(int st=0;st<steps;st++){f T=t0*powf(t1/t0,(f)st/steps);int i=g()%n;f x=p[2*i],y=p[2*i+1];f u=U();
      if(u<.72f){f h=expf(-7.6f*U());x+=h*(U()-.5f);y+=h*(U()-.5f);}
      else if(u<.8f){int j=g()%n;f a=6.2831853f*U(),d=U()<.6f?expf(-7.5f*U()):2.0005f;x=p[2*j]+d*cosf(a);y=p[2*j+1]+d*sinf(a);}
      else if(u<.94f){int a=g()%n,b=g()%n,d=g()%n;f h=.004f*U();x=p[2*a]+p[2*b]-p[2*d]+h*(U()-.5f);y=p[2*a+1]+p[2*b+1]-p[2*d+1]+h*(U()-.5f);}
      else {int j=g()%n,b=g()%n;f a=1.0471976f*(1+g()%2);f vx=p[2*b]-p[2*j],vy=p[2*b+1]-p[2*j+1];x=p[2*j]+cosf(a)*vx-sinf(a)*vy;y=p[2*j+1]+sinf(a)*vx+cosf(a)*vy;}
      if(x*x+y*y>R*R)continue;double d=0;
      for(int j=0;j<n;j++)if(j!=i){f*z=&nv[j*H];look(hypotf(x-p[2*j],y-p[2*j+1]),z);const f*o=&v[(j*n+i)*H];d+=2*(sg(q,z)-sg(q,o));for(int k=0;k<n;k++)if(k!=i&&k!=j){d+=pr(q,z,&v[(j*n+k)*H])-pr(q,o,&v[(j*n+k)*H]);if(k<j)d+=pr(q,z,&nv[k*H])-pr(q,o,&v[(i*n+k)*H]);}}
      if(d<=0||U()<exp(-d/T)){p[2*i]=x;p[2*i+1]=y;cur+=d;for(int j=0;j<n;j++)if(j!=i){memcpy(&v[(j*n+i)*H],&nv[j*H],H*4);memcpy(&v[(i*n+j)*H],&nv[j*H],H*4);}if(cur<best){best=cur;bp=p;}}}
    for(int i=0;i<2*n;i++)X[2*n*t+i]=bp[i];eo[t]=best;}
}
