// far.cpp: value of the inequality when only partners within R0 enter the quadratics; a partner beyond R0 costs beta_l = max(q_l(0,0), 0) where it reaches the unit circle but not the level
#include <cmath>
#include <vector>
using namespace std; typedef float f; static const f S3=1.7320508075688772f;
extern "C" void farval(int m,int n,const double*X,int S,const f*A,const f*U,int L,const f*thr,const f*wt,const f*q,int nr,const f*R0,double*out){ // out[m][nr]
  #pragma omp parallel for schedule(dynamic)
  for(int t=0;t<m;t++){const double*p=X+2*n*t;vector<f> w(n*S),d(n);vector<int> M(S),N(S),D(S);for(int r=0;r<nr;r++)out[t*nr+r]=0;
    for(int k=0;k<n;k++){for(int j=0;j<n;j++)if(j!=k){f x=p[2*j]-p[2*k],y=p[2*j+1]-p[2*k+1];d[j]=hypotf(x,y);f*W=&w[j*S];
        #pragma omp simd
        for(int s=0;s<S;s++){f ca=cosf(A[s]),sa=sinf(A[s]),cu=cosf(U[s]),su=sinf(U[s]),a=ca*x-sa*y,Y=sa*x+ca*y,b=rintf(Y/S3);Y-=b*S3;a-=b;a-=2*rintf(a/2);f mx=0;
          #define T(dx,dy) {f u=a+(dx),v=Y+(dy);f e=2*(cu*u+su*v)/(u*u+v*v+1e-9f);mx=e>mx?e:mx;}
          T(0,0)T(2,0)T(-2,0)T(1,S3)T(-1,S3)T(3,S3)T(-3,S3)T(1,-S3)T(-1,-S3)T(3,-S3)T(-3,-S3) W[s]=mx;}}
      for(int r=0;r<nr;r++)for(int l=0;l<L;l++){const f*Q=q+6*l;f h=thr[l],be=Q[0]>0?Q[0]:0;fill(M.begin(),M.end(),0);fill(N.begin(),N.end(),0);fill(D.begin(),D.end(),0);
        for(int j=0;j<n;j++)if(j!=k){const f*W=&w[j*S];if(d[j]<=R0[r])for(int s=0;s<S;s++){M[s]+=W[s]<=1;N[s]+=W[s]<=h;}else for(int s=0;s<S;s++)D[s]+=(W[s]<=1)-(W[s]<=h);}
        double z=0;const f*V=wt+l*S;for(int s=0;s<S;s++){f a=M[s],b=N[s];z+=V[s]*(Q[0]+a*(Q[1]+Q[3]*a+Q[4]*b)+b*(Q[2]+Q[5]*b)-be*D[s]);}out[t*nr+r]+=1e4*z/S;}}}
}
#undef T
extern "C" void farfeat(int m,int n,const double*X,int S,const f*A,const f*U,int L,const f*thr,const f*wt,int nr,const f*R0,double*out){ // out[m][nr]
  #pragma omp parallel for schedule(dynamic)
  for(int t=0;t<m;t++){const double*p=X+2*n*t;vector<f> w(n*S),d(n);vector<int> M(S),N(S),D(S);for(int r=0;r<nr*L*7;r++)out[(size_t)t*nr*L*7+r]=0;
    for(int k=0;k<n;k++){for(int j=0;j<n;j++)if(j!=k){f x=p[2*j]-p[2*k],y=p[2*j+1]-p[2*k+1];d[j]=hypotf(x,y);f*W=&w[j*S];
        #pragma omp simd
        for(int s=0;s<S;s++){f ca=cosf(A[s]),sa=sinf(A[s]),cu=cosf(U[s]),su=sinf(U[s]),a=ca*x-sa*y,Y=sa*x+ca*y,b=rintf(Y/S3);Y-=b*S3;a-=b;a-=2*rintf(a/2);f mx=0;
          #define T(dx,dy) {f u=a+(dx),v=Y+(dy);f e=2*(cu*u+su*v)/(u*u+v*v+1e-9f);mx=e>mx?e:mx;}
          T(0,0)T(2,0)T(-2,0)T(1,S3)T(-1,S3)T(3,S3)T(-3,S3)T(1,-S3)T(-1,-S3)T(3,-S3)T(-3,-S3) W[s]=mx;}}
      for(int r=0;r<nr;r++)for(int l=0;l<L;l++){f h=thr[l];fill(M.begin(),M.end(),0);fill(N.begin(),N.end(),0);fill(D.begin(),D.end(),0);
        for(int j=0;j<n;j++)if(j!=k){const f*W=&w[j*S];if(d[j]<=R0[r])for(int s=0;s<S;s++){M[s]+=W[s]<=1;N[s]+=W[s]<=h;}else for(int s=0;s<S;s++)D[s]+=(W[s]<=1)-(W[s]<=h);}
        double z[7]={0};const f*V=wt+l*S;for(int s=0;s<S;s++){f a=M[s],b=N[s],v=V[s];z[0]+=v;z[1]+=v*a;z[2]+=v*b;z[3]+=v*a*a;z[4]+=v*a*b;z[5]+=v*b*b;z[6]+=v*D[s];}for(int e=0;e<7;e++)out[((size_t)(t*nr+r)*L+l)*7+e]+=1e4*z[e]/S;}}}
}
