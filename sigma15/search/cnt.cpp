// q.cpp: counts of far partners by level, for the averaged inequality with all partners credited (see README.md)
// shared library for lp.py.  Build: g++ -O3 -march=native -ffast-math -fopenmp -shared -fPIC q.cpp -o q.so
#include <cmath>
#include <vector>
#include <cstring>
#include <random>
#include <algorithm>
using namespace std; typedef float f; static const f S3=1.7320508075688772f;
static int S,L; static vector<f> ca,sa,cu,su; static vector<f> thr,wt; // wt[l*S+s]: weight of level l at sample s (0 beyond the hexagon)
extern "C" void setup(int S_,int L_,const f*a,const f*u,const f*thr_,const f*wt_){S=S_;L=L_;ca.resize(S);sa=ca;cu=ca;su=ca;for(int i=0;i<S;i++){ca[i]=cosf(a[i]);sa[i]=sinf(a[i]);cu[i]=cosf(u[i]);su[i]=sinf(u[i]);}thr.assign(thr_,thr_+L);wt.assign(wt_,wt_+L*S);}
// 1/rho of the region W(x) in direction u, for x rotated by alpha: max over the copies x' of 2 u.x'/|x'|^2
static void inv(f x,f y,f*w){
  const f*CA=ca.data(),*SA=sa.data(),*CU=cu.data(),*SU=su.data();
  #pragma omp simd
  for(int s=0;s<S;s++){f X=CA[s]*x-SA[s]*y,Y=SA[s]*x+CA[s]*y;f b=rintf(Y/S3);Y-=b*S3;X-=b;X-=2*rintf(X/2);f m=0;
    #define T(dx,dy) {f p=X+(dx),q=Y+(dy);f d=2*(CU[s]*p+SU[s]*q)/(p*p+q*q+1e-9f);m=d>m?d:m;}
    T(0,0)T(2,0)T(-2,0)T(1,S3)T(-1,S3)T(3,S3)T(-3,S3)T(1,-S3)T(-1,-S3)T(3,-S3)T(-3,-S3)
    w[s]=m;}
}
// features: for each set, level l: mean over samples, sum over k of wt * [1,M,N,MM,MN,NN]; M = count at level 0
extern "C" void feat(int m,int n,const double*X,double*out,int full){
  #pragma omp parallel for schedule(dynamic)
  for(int t=0;t<m;t++){const double*p=X+2*n*t;vector<f> w(S),c(L*S);vector<double> o(L*6,0.);
    for(int k=0;k<n;k++){fill(c.begin(),c.end(),0.f);for(int j=0;j<n;j++)if(j!=k){inv(p[2*j]-p[2*k],p[2*j+1]-p[2*k+1],w.data());for(int l=0;l<L;l++){f h=thr[l];f*C=&c[l*S];for(int s=0;s<S;s++)C[s]+=w[s]<=h;}}
      for(int l=0;l<L;l++){f a0=0,a1=0,a2=0,a3=0,a4=0,a5=0;const f*W=&wt[l*S],*N=&c[l*S],*M=&c[0];
        if(full){for(int s=0;s<S;s++)a0+=W[s]*(N[s]>0);o[l*6]+=a0/S;continue;}
        #pragma omp simd reduction(+:a0,a1,a2,a3,a4,a5)
        for(int s=0;s<S;s++){f v=W[s];a0+=v;a1+=v*M[s];a2+=v*N[s];a3+=v*M[s]*M[s];a4+=v*M[s]*N[s];a5+=v*N[s]*N[s];}
        f a[6]={a0,a1,a2,a3,a4,a5};for(int i=0;i<6;i++)o[l*6+i]+=a[i]/S;}}
    memcpy(out+t*L*6,o.data(),L*6*8);}
}
// near version: the products only over partners within R0: for each set, level l: mean over samples, sum over k of wt * [1,M,N,MM,MN,NN]; M = count at level 0
extern "C" void featn(int m,int n,const double*X,double*out,f R0){
  #pragma omp parallel for schedule(dynamic)
  for(int t=0;t<m;t++){const double*p=X+2*n*t;vector<f> w(S),c(L*S),cn(L*S);vector<double> o(L*6,0.);
    for(int k=0;k<n;k++){fill(c.begin(),c.end(),0.f);fill(cn.begin(),cn.end(),0.f);for(int j=0;j<n;j++)if(j!=k){inv(p[2*j]-p[2*k],p[2*j+1]-p[2*k+1],w.data());for(int l=0;l<L;l++){f h=thr[l];f*C=&c[l*S];for(int s=0;s<S;s++)C[s]+=w[s]<=h;if(hypot(p[2*j]-p[2*k],p[2*j+1]-p[2*k+1])<=R0){f*D=&cn[l*S];for(int s=0;s<S;s++)D[s]+=w[s]<=h;}}}
      for(int l=0;l<L;l++){f a0=0,a1=0,a2=0,a3=0,a4=0,a5=0;const f*W=&wt[l*S],*N=&c[l*S],*M=&c[0];
        const f*Nn=&cn[l*S],*Mn=&cn[0];
        #pragma omp simd reduction(+:a0,a1,a2,a3,a4,a5)
        for(int s=0;s<S;s++){f v=W[s];a0+=v;a1+=v*M[s];a2+=v*N[s];a3+=v*Mn[s]*Mn[s];a4+=v*Mn[s]*Nn[s];a5+=v*Nn[s]*Nn[s];}
        f a[6]={a0,a1,a2,a3,a4,a5};for(int i=0;i<6;i++)o[l*6+i]+=a[i]/S;}}
    memcpy(out+t*L*6,o.data(),L*6*8);}
}
static f energy(const f*c,const f*q){double e=0;const f*M=c;for(int l=0;l<L;l++){const f*Q=q+6*l,*W=&wt[l*S],*N=c+l*S;f a=0;
  #pragma omp simd reduction(+:a)
  for(int s=0;s<S;s++)a+=W[s]*(Q[0]+M[s]*(Q[1]+Q[3]*M[s]+Q[4]*N[s])+N[s]*(Q[2]+Q[5]*N[s]));e+=a;}return e/S;}
// anneal: minimize sum_k energy_k over n-point sets; X in/out (best), e out
extern "C" void anneal(int m,int n,double*X,double*eo,const f*q,int steps,f t0,f t1,f R,int seed){
  #pragma omp parallel for schedule(dynamic)
  for(int t=0;t<m;t++){mt19937 g(seed*1000003+t);auto U=[&]{return (g()>>8)*(1.f/16777216);};
    vector<f> p(2*n),bp;for(int i=0;i<2*n;i++)p[i]=X[2*n*t+i];
    vector<f> w(n*n*S),c(n*L*S,0.f),nc(n*L*S),nw(2*n*S),e(n),ne(n);
    auto cnt=[&](f*C,const f*v,f sg){for(int l=0;l<L;l++){f h=thr[l];f*D=C+l*S;
      #pragma omp simd
      for(int s=0;s<S;s++)D[s]+=v[s]<=h?sg:0.f;}};
    f cur=0;for(int k=0;k<n;k++){for(int j=0;j<n;j++)if(j!=k){inv(p[2*j]-p[2*k],p[2*j+1]-p[2*k+1],&w[(k*n+j)*S]);cnt(&c[k*L*S],&w[(k*n+j)*S],1);}cur+=e[k]=energy(&c[k*L*S],q);}
    f best=cur;bp=p;
    for(int st=0;st<steps;st++){f T=t0*powf(t1/t0,(f)st/steps);int i=g()%n;f x=p[2*i],y=p[2*i+1];f u=U();
      #define P(a) p[2*(a)],p[2*(a)+1]
      if(u<.72f){f h=expf(-7.6f*U());x+=h*(U()-.5f);y+=h*(U()-.5f);}
      else if(u<.8f){int j=g()%n;f a=6.2831853f*U(),d=U()<.6f?expf(-7.5f*U()):2.0005f;x=p[2*j]+d*cosf(a);y=p[2*j+1]+d*sinf(a);}
      else if(u<.94f){int a=g()%n,b=g()%n,d=g()%n;f h=.004f*U();x=p[2*a]+p[2*b]-p[2*d]+h*(U()-.5f);y=p[2*a+1]+p[2*b+1]-p[2*d+1]+h*(U()-.5f);}
      else {int j=g()%n,b=g()%n;f a=1.0471976f*(1+g()%2);f vx=p[2*b]-p[2*j],vy=p[2*b+1]-p[2*j+1];x=p[2*j]+cosf(a)*vx-sinf(a)*vy;y=p[2*j+1]+sinf(a)*vx+cosf(a)*vy;}
      if(x*x+y*y>R*R)continue;f tot=0;fill(&nc[i*L*S],&nc[i*L*S]+L*S,0.f);
      for(int j=0;j<n;j++)if(j!=i){f dx=x-p[2*j],dy=y-p[2*j+1];inv(dx,dy,&nw[j*S]);memcpy(&nc[j*L*S],&c[j*L*S],L*S*4);cnt(&nc[j*L*S],&w[(j*n+i)*S],-1);cnt(&nc[j*L*S],&nw[j*S],1);tot+=ne[j]=energy(&nc[j*L*S],q);
        inv(-dx,-dy,&nw[(n+j)*S]);cnt(&nc[i*L*S],&nw[(n+j)*S],1);}
      tot+=ne[i]=energy(&nc[i*L*S],q);
      if(tot<=cur||U()<expf((cur-tot)/T)){p[2*i]=x;p[2*i+1]=y;cur=tot;e=ne;c.swap(nc);for(int j=0;j<n;j++)if(j!=i){memcpy(&w[(j*n+i)*S],&nw[j*S],S*4);memcpy(&w[(i*n+j)*S],&nw[(n+j)*S],S*4);}
        if(cur<best){best=cur;bp=p;}}}
    for(int i=0;i<2*n;i++)X[2*n*t+i]=bp[i];eo[t]=best;}
}
// counts by sample: out[t][k][l][s] (uint8), for proj.py
extern "C" void counts(int m,int n,const double*X,unsigned char*out){
  #pragma omp parallel for schedule(dynamic)
  for(int t=0;t<m;t++){const double*p=X+2*n*t;vector<f> w(S);
    for(int k=0;k<n;k++){unsigned char*o=out+((size_t)t*n+k)*L*S;memset(o,0,(size_t)L*S);for(int j=0;j<n;j++)if(j!=k){inv(p[2*j]-p[2*k],p[2*j+1]-p[2*k+1],w.data());for(int l=0;l<L;l++){f h=thr[l];unsigned char*O=o+(size_t)l*S;for(int s=0;s<S;s++)O[s]+=w[s]<=h;}}}}
}
// cell losses: pair averages bounded on cells of radius dl around every partner (inner D, outer N; sampled at cp points of the cell).
// out[t][0..2]: sum over k, levels of the loss from the terms D D, D N, N N, for q = q3 DD-type coefficients cD[l], cDN[l] >= 0, cN[l] <= 0
extern "C" void cellloss(int m,int n,const double*X,const f*cD,const f*cDN,const f*cN,f dl,double*out,double rmin,double rmax){
  #pragma omp parallel for schedule(dynamic)
  for(int t=0;t<m;t++){const double*p=X+2*n*t;vector<f> w(5*S);vector<f> A(12*L*S);double r3[3]={0,0,0};
    for(int k=0;k<n;k++){fill(A.begin(),A.end(),0.f);
      for(int j=0;j<n;j++)if(j!=k){double x=p[2*j]-p[2*k],y=p[2*j+1]-p[2*k+1],r=hypot(x,y),e=(r>=rmin&&r<rmax)?dl:0,ex=x/r*e,ey=y/r*e;
        inv(x,y,&w[0]);inv(x+ex,y+ey,&w[S]);inv(x-ex,y-ey,&w[2*S]);inv(x-ey,y+ex,&w[3*S]);inv(x+ey,y-ex,&w[4*S]);
        for(int l=0;l<L;l++){f h=thr[l];if(cD[l]==0&&cDN[l]==0&&cN[l]==0)continue;f*a=&A[12*l*S];
          #pragma omp simd
          for(int s=0;s<S;s++){f dm=1,nm=1,np=0,d0=0,n0=0;for(int c=0;c<5;c++){f v=w[c*S+s];f M=v<=1.f?1.f:0.f,N=v<=h?1.f:0.f,D=M-N;if(!c){d0=D;n0=N;}dm=dm<D?dm:D;nm=nm<N?nm:N;np=np>N?np:N;}
            a[s]+=d0;a[S+s]+=n0;a[2*S+s]+=dm;a[3*S+s]+=nm;a[4*S+s]+=np;}}}
      for(int l=0;l<L;l++){if(cD[l]==0&&cDN[l]==0&&cN[l]==0)continue;f*a=&A[12*l*S];const f*W=&wt[l*S];double z0=0,z1=0,z2=0;
        for(int s=0;s<S;s++){f d0=a[s],n0=a[S+s],dm=a[2*S+s],nm=a[3*S+s],np=a[4*S+s];z0+=W[s]*(d0*d0-d0-dm*dm+dm);z1+=W[s]*(d0*n0-dm*nm);z2+=W[s]*(np*np-np-n0*n0+n0);}
        r3[0]+=cD[l]*z0/S;r3[1]+=cDN[l]*z1/S;r3[2]+=-cN[l]*z2/S;}}
    for(int i=0;i<3;i++)out[3*t+i]=1e4*r3[i];}
}
// pair term of one centre: partners at (r,0) and s(cos th, sin th): sum over levels of the mean of W [2 q3 MiMj + q4 (MiNj+NiMj) + 2 q5 NiNj], units 1e-4
extern "C" void pairval(int m,const double*R,const f*q,double*out){
  #pragma omp parallel for schedule(dynamic,64)
  for(int t=0;t<m;t++){static thread_local vector<f> a,b;a.resize(S);b.resize(S);inv(R[3*t],0,a.data());inv(R[3*t+1]*cos(R[3*t+2]),R[3*t+1]*sin(R[3*t+2]),b.data());double z=0;
    for(int l=0;l<L;l++){f q3=2*q[6*l+3],q4=q[6*l+4],q5=2*q[6*l+5];if(q3==0&&q4==0&&q5==0)continue;const f*W=&wt[l*S];f h=thr[l],o=0;
      #pragma omp simd reduction(+:o)
      for(int s=0;s<S;s++){f A=a[s]<=1.f?1.f:0.f,B=b[s]<=1.f?1.f:0.f,c=a[s]<=h?1.f:0.f,d=b[s]<=h?1.f:0.f;o+=W[s]*(q3*A*B+q4*(A*d+c*B)+q5*c*d);}
      z+=o;}
    out[t]=1e4*z/S;}
}
// second-order remainder: only places where the indicators of BOTH partners change inside their cells (radius dl) count. sets of 3 points; sum over centres
extern "C" void strips(int m,const double*X,const f*cD,const f*cDN,const f*cN,f dl,double*out){
  #pragma omp parallel for schedule(dynamic)
  for(int t=0;t<m;t++){const double*p=X+6*t;vector<f> w(10*S);double R=0;
    for(int k=0;k<3;k++){int c=0;for(int j=0;j<3;j++)if(j!=k){double x=p[2*j]-p[2*k],y=p[2*j+1]-p[2*k+1],r=hypot(x,y),ex=x/r*dl,ey=y/r*dl;f*W=&w[5*S*c++];inv(x,y,W);inv(x+ex,y+ey,W+S);inv(x-ex,y-ey,W+2*S);inv(x-ey,y+ex,W+3*S);inv(x+ey,y-ex,W+4*S);}
      for(int l=0;l<L;l++){f h=thr[l],a=2*cD[l],b=cDN[l],g=-2*cN[l];if(a==0&&b==0&&g==0)continue;const f*W=&wt[l*S];double z=0;
        #pragma omp simd reduction(+:z)
        for(int s=0;s<S;s++){f sD[2],sN[2];for(int i=0;i<2;i++){f dm=1,dp=0,nm=1,np=0;for(int q=0;q<5;q++){f v=w[(5*i+q)*S+s],M=v<=1.f?1.f:0.f,N=v<=h?1.f:0.f,D=M-N;dm=min(dm,D);dp=max(dp,D);nm=min(nm,N);np=max(np,N);}sD[i]=dp-dm;sN[i]=np-nm;}
          z+=W[s]*(a*sD[0]*sD[1]+b*(sD[0]*sN[1]+sN[0]*sD[1])+g*sN[0]*sN[1]);}
        R+=z/S;}}
    out[t]=1e4*R;}
}
