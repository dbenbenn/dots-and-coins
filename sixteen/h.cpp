// h.cpp: joint histograms of the counts (M, N_l), l = 1..L, over rotations and directions; annealing against arbitrary tables phi_l(M, N).
// Build: g++ -O3 -march=native -ffast-math -fopenmp -shared -fPIC h.cpp -o h.so
// Conventions as ../fifteen/q.cpp. Level 0 = unit circle (M). n <= 32, index 32 M + N, tables of 1024.
#include <cmath>
#include <vector>
#include <cstring>
#include <random>
#include <algorithm>
#include <cstdint>
using namespace std; typedef float f; typedef uint8_t b8; static const f S3=1.7320508075688772f;
static int S,L; static vector<f> ca,sa,cu,su,thr,wt;
extern "C" void setup(int S_,int L_,const f*a,const f*u,const f*thr_,const f*wt_){S=S_;L=L_;ca.resize(S);sa=ca;cu=ca;su=ca;for(int i=0;i<S;i++){ca[i]=cosf(a[i]);sa[i]=sinf(a[i]);cu[i]=cosf(u[i]);su[i]=sinf(u[i]);}thr.assign(thr_,thr_+L);wt.assign(wt_,wt_+L*S);}
static void inv(f x,f y,f*w){
  const f*CA=ca.data(),*SA=sa.data(),*CU=cu.data(),*SU=su.data();
  #pragma omp simd
  for(int s=0;s<S;s++){f X=CA[s]*x-SA[s]*y,Y=SA[s]*x+CA[s]*y;f b=rintf(Y/S3);Y-=b*S3;X-=b;X-=2*rintf(X/2);f m=0;
    #define T(dx,dy) {f p=X+(dx),q=Y+(dy);f d=2*(CU[s]*p+SU[s]*q)/(p*p+q*q+1e-9f);m=d>m?d:m;}
    T(0,0)T(2,0)T(-2,0)T(1,S3)T(-1,S3)T(3,S3)T(-3,S3)T(1,-S3)T(-1,-S3)T(3,-S3)T(-3,-S3)
    w[s]=m;}
}
static void cnt(b8*C,const f*v,int sg){for(int l=0;l<L;l++){f h=thr[l];b8*D=C+l*S;
  #pragma omp simd
  for(int s=0;s<S;s++)D[s]+=v[s]<=h?(b8)sg:(b8)0;}}
// hist: out[t][k][l][1024], mean over samples of wt; perk=0: summed over k
extern "C" void hist(int m,int n,const double*X,double*out,int perk){
  #pragma omp parallel for schedule(dynamic)
  for(int t=0;t<m;t++){const double*p=X+2*n*t;vector<f> w(S);vector<b8> c(L*S);
    double*O=out+(size_t)t*(perk?n:1)*L*1024;fill(O,O+(size_t)(perk?n:1)*L*1024,0.);
    for(int k=0;k<n;k++){fill(c.begin(),c.end(),0);for(int j=0;j<n;j++)if(j!=k){inv(p[2*j]-p[2*k],p[2*j+1]-p[2*k+1],w.data());cnt(c.data(),w.data(),1);}
      double*o=O+(perk?(size_t)k*L*1024:0);for(int l=1;l<L;l++){const f*W=&wt[l*S];const b8*N=&c[l*S],*M=&c[0];double*h=o+l*1024;for(int s=0;s<S;s++)h[M[s]*32+N[s]]+=W[s]/S;}}}
}
// menu: NQ tables q[i][l][1024]; energy of point k: mode 0: single table; 1: max over i of the sum over l; 2: sum over l of max over i. mode 3: max over i of the sum over ALL k.
static int NQ,MODE,NC=0; static vector<f> ch; // channels for modes 4, 5: per-sample weights ch[c*S+s]
extern "C" void channels(int nc,const f*c){NC=nc;ch.assign(c,c+(size_t)nc*S);}
// mode 4: max over i of (e0 + hypot(e1,e2)) (channels 1, cos 6a, sin 6a; the best weight 1 + cos(6a - phase)); 5: max over i and channel (rotation windows)
static void enk(const b8*c,const f*q,f*e){const b8*M=c;
  if(MODE>=4){static thread_local vector<f> a;a.resize(S);for(int i=0;i<NQ;i++){fill(a.begin(),a.end(),0.f);f*A=a.data();for(int l=1;l<L;l++){const f*Q=q+(i*L+l)*1024,*W=&wt[l*S];const b8*N=c+l*S;
      #pragma omp simd
      for(int s=0;s<S;s++)A[s]+=W[s]*Q[((int)M[s]<<5)+N[s]];}
    for(int h=0;h<NC;h++){const f*C=&ch[h*S];f b=0;
      #pragma omp simd reduction(+:b)
      for(int s=0;s<S;s++)b+=A[s]*C[s];e[i*NC+h]=b/S;}}return;}
  for(int i=0;i<NQ;i++)for(int l=1;l<L;l++){const f*Q=q+(i*L+l)*1024,*W=&wt[l*S];const b8*N=c+l*S;f a=0;
  #pragma omp simd reduction(+:a)
  for(int s=0;s<S;s++)a+=W[s]*Q[((int)M[s]<<5)+N[s]];e[i*L+l]=a/S;}}
// mode 6: the phase comes from the pair sum Z = sum over pairs g(r) e^{6 i phi}; value = max over i and over the weights w (rows of FW: NW x NH) of a0 + sum_m w_m Re(conj(Z/|Z|)^m A_m)
static f LAM=0;extern "C" void penalty(f x){LAM=x;}
static vector<f> GR,FW; static f GH; static int NWt;
extern "C" void rule(int ng,f h,const f*g,int nw,int nh,const f*fw){GR.assign(g,g+ng);GH=h;NWt=nw;FW.assign(fw,fw+nw*nh);}
// grid part of a triangle inequality: sum over base points k and pairs of partners of u(r,s,theta), linear hats (as t3.cpp)
static vector<f> GUr,GUt,GUu; extern "C" void grid(int nr,const f*r,int nt,const f*t,const f*u){GUr.assign(r,r+nr);GUt.assign(t,t+nt);if(nr)GUu.assign(u,u+nr*(nr+1)/2*nt);else GUu.clear();}
static inline void loc(const vector<f>&N,f x,int&i,f&a){int n=N.size();if(x>=N[n-1]){i=n-2;a=1;return;}i=upper_bound(N.begin(),N.end(),x)-N.begin()-1;if(i<0)i=0;a=(x-N[i])/(N[i+1]-N[i]);if(a<0)a=0;}
static f gridsum(const f*p,int n){double tot=0;int nt=GUt.size();for(int k=0;k<n;k++){f x[32],y[32],a[32];int I[32],q=0;for(int j=0;j<n;j++)if(j!=k){f X=p[2*j]-p[2*k],Y=p[2*j+1]-p[2*k+1],r=hypotf(X,Y)+1e-20f;x[q]=X/r;y[q]=Y/r;loc(GUr,r,I[q],a[q]);q++;}
    for(int i=0;i<q;i++)for(int j=0;j<i;j++){f c=x[i]*x[j]+y[i]*y[j];f th=acosf(min(1.f,max(-1.f,c)));int K;f g;loc(GUt,th,K,g);for(int z=0;z<4;z++){int A=I[i]+(z&1),B=I[j]+(z>>1);f w=((z&1)?a[i]:1-a[i])*((z>>1)?a[j]:1-a[j]);if(A<B)swap(A,B);const f*u=&GUu[(A*(A+1)/2+B)*nt+K];tot+=w*((1-g)*u[0]+g*u[1]);}}}return tot;}
static f comb0(const f*e,int n,const f*p);
static f comb(const f*e,int n,const f*p){return comb0(e,n,p)+(GUu.empty()?0.f:gridsum(p,n));}
static f comb0(const f*e,int n,const f*p){
  if(MODE==6||MODE==7){static thread_local vector<f> z;z.assign(2*(n+1),0.f);int ng=GR.size();for(int i=0;i<n;i++)for(int j=0;j<i;j++){f x=p[2*i]-p[2*j],y=p[2*i+1]-p[2*j+1],r2=x*x+y*y+1e-20f,r=sqrtf(r2),t=min(r/GH,ng-1.001f);int b=(int)t;f g=GR[b]+(t-b)*(GR[b+1]-GR[b]);
      f a=(x*x-y*y)/r2,c=2*x*y/r2;f a3=g*(a*a*a-3*a*c*c),c3=g*(3*a*a*c-c*c*c);for(int k:{n,i,j}){z[2*k]+=a3;z[2*k+1]+=c3;}}
    if(LAM>0){f a=0;for(int k=0;k<n;k++)a+=e[k*NC];return a+LAM*hypotf(z[2*n],z[2*n+1]);} // penalty: uniform average, Z forced to 0
    int nh=(NC-1)/2;f b=-1e9;for(int i=0;i<NQ;i++){f a[64]={0};for(int k=0;k<n;k++)for(int h=0;h<NC;h++)a[h]+=e[(k*NQ+i)*NC+h];
      for(int k=(MODE==7?0:n);k<=n;k++){f zz=hypotf(z[2*k],z[2*k+1])+1e-12f,zx=z[2*k]/zz,zy=z[2*k+1]/zz; // mode 7: also the phases of the n local sums Z_k
      for(int w=0;w<NWt;w++){f v=a[0],cx=1,cy=0;for(int m=0;m<nh;m++){f t=cx*zx-cy*zy;cy=cx*zy+cy*zx;cx=t;v+=FW[w*nh+m]*(cx*a[1+2*m]-cy*a[2+2*m]);}b=max(b,v);}}}return b;} // e[k][i][l]
  if(MODE>=4){f b=-1e9;for(int i=0;i<NQ;i++){f a[64]={0};for(int k=0;k<n;k++)for(int h=0;h<NC;h++)a[h]+=e[(k*NQ+i)*NC+h];if(MODE==4)b=max(b,a[0]+hypotf(a[1],a[2]));else for(int h=0;h<NC;h++)b=max(b,a[h]);}return b;}
  if(MODE==3){f b=-1e9;for(int i=0;i<NQ;i++){f a=0;for(int k=0;k<n;k++)for(int l=1;l<L;l++)a+=e[(k*NQ+i)*L+l];b=max(b,a);}return b;}
  f tot=0;for(int k=0;k<n;k++){const f*E=e+k*NQ*L;if(MODE==2){for(int l=1;l<L;l++){f b=-1e9;for(int i=0;i<NQ;i++)b=max(b,E[i*L+l]);tot+=b;}}
    else{f b=-1e9;for(int i=0;i<NQ;i++){f a=0;for(int l=1;l<L;l++)a+=E[i*L+l];b=max(b,a);}tot+=b;}}return tot;}
extern "C" void anneal(int m,int n,double*X,double*eo,int nq,int mode,const f*q,int steps,f t0,f t1,f R,int seed,f dmin){
  NQ=nq;MODE=mode;
  #pragma omp parallel for schedule(dynamic)
  for(int t=0;t<m;t++){mt19937 g(seed*1000003+t);auto U=[&]{return (g()>>8)*(1.f/16777216);};
    vector<f> p(2*n),bp;for(int i=0;i<2*n;i++)p[i]=X[2*n*t+i];int K=NQ*(MODE>=4?NC:L);
    vector<f> w(n*n*S),nw(2*n*S),e(n*K),ne(n*K);vector<b8> c(n*L*S,0),nc(n*L*S);
    for(int k=0;k<n;k++){for(int j=0;j<n;j++)if(j!=k){inv(p[2*j]-p[2*k],p[2*j+1]-p[2*k+1],&w[(k*n+j)*S]);cnt(&c[k*L*S],&w[(k*n+j)*S],1);}enk(&c[k*L*S],q,&e[k*K]);}
    f cur=comb(e.data(),n,p.data()),best=cur;bp=p;
    for(int st=0;st<steps;st++){f T=t0*powf(t1/t0,(f)st/steps);int i=g()%n;f x=p[2*i],y=p[2*i+1];f u=U();
      if(u<.72f){f h=expf(-7.6f*U());x+=h*(U()-.5f);y+=h*(U()-.5f);}
      else if(u<.8f){int j=g()%n;f a=6.2831853f*U(),d=U()<.6f?expf(-7.5f*U()):2.0005f;x=p[2*j]+d*cosf(a);y=p[2*j+1]+d*sinf(a);}
      else if(u<.94f){int a=g()%n,b=g()%n,d=g()%n;f h=.004f*U();x=p[2*a]+p[2*b]-p[2*d]+h*(U()-.5f);y=p[2*a+1]+p[2*b+1]-p[2*d+1]+h*(U()-.5f);}
      else {int j=g()%n,b=g()%n;f a=1.0471976f*(1+g()%2);f vx=p[2*b]-p[2*j],vy=p[2*b+1]-p[2*j+1];x=p[2*j]+cosf(a)*vx-sinf(a)*vy;y=p[2*j+1]+sinf(a)*vx+cosf(a)*vy;}
      if(x*x+y*y>R*R)continue;bool bad=false;for(int j=0;j<n;j++)if(j!=i&&hypotf(x-p[2*j],y-p[2*j+1])<dmin)bad=true;if(bad)continue;
      fill(&nc[i*L*S],&nc[i*L*S]+L*S,0);
      for(int j=0;j<n;j++)if(j!=i){f dx=x-p[2*j],dy=y-p[2*j+1];inv(dx,dy,&nw[j*S]);memcpy(&nc[j*L*S],&c[j*L*S],L*S);cnt(&nc[j*L*S],&w[(j*n+i)*S],-1);cnt(&nc[j*L*S],&nw[j*S],1);enk(&nc[j*L*S],q,&ne[j*K]);
        inv(-dx,-dy,&nw[(n+j)*S]);cnt(&nc[i*L*S],&nw[(n+j)*S],1);}
      enk(&nc[i*L*S],q,&ne[i*K]);f px=p[2*i],py=p[2*i+1];p[2*i]=x;p[2*i+1]=y;f tot=comb(ne.data(),n,p.data());p[2*i]=px;p[2*i+1]=py;
      if(tot<=cur||U()<expf((cur-tot)/T)){p[2*i]=x;p[2*i+1]=y;cur=tot;e=ne;c.swap(nc);for(int j=0;j<n;j++)if(j!=i){memcpy(&w[(j*n+i)*S],&nw[j*S],S*4);memcpy(&w[(i*n+j)*S],&nw[(n+j)*S],S*4);}
        if(cur<best){best=cur;bp=p;}}}
    for(int i=0;i<2*n;i++)X[2*n*t+i]=bp[i];eo[t]=best;}
}
// cov: area of the shifts (mean over rotations) whose copy covers all points, by a grid of shifts; also the least number of uncovered points
extern "C" void cov(int m,int n,const double*X,double*out,int NA,int NG){
  #pragma omp parallel for schedule(dynamic)
  for(int t=0;t<m;t++){const double*p=X+2*n*t;long tot=0;for(int a=0;a<NA;a++){double th=M_PI/3*(a+.5)/NA,C=cos(th),D=sin(th);f x[64],y[64];for(int i=0;i<n;i++){x[i]=C*p[2*i]-D*p[2*i+1];y[i]=D*p[2*i]+C*p[2*i+1];}
      for(int g=0;g<NG;g++)for(int h=0;h<NG;h++){f sx=2*(g+.5f)/NG+(h+.5f)/NG,sy=S3*(h+.5f)/NG;int ok=1;for(int i=0;i<n&&ok;i++){f X=x[i]+sx,Y=y[i]+sy;f b=rintf(Y/S3);f best=9;for(int e=-1;e<=1;e++){f yy=Y-(b+e)*S3,xx=X-(b+e);xx-=2*rintf(xx/2);best=min(best,xx*xx+yy*yy);}ok=best<1;}tot+=ok;}}
    out[t]=2*sqrt(3.)*tot/((double)NA*NG*NG);}
}
