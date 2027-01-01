// t3.cpp: averages T3(x1,x2,x3) of the cubic form in three distinct partners; and pairs of partners of a set. g++ -O3 -march=native -ffast-math -fopenmp -shared -fPIC t3.cpp -o t3.so
#include <cmath>
#include <vector>
#include <random>
#include <algorithm>
#include <cstring>
using namespace std; typedef float f; static const f S3=1.7320508075688772f;
static int S,L; static vector<f> ca,sa,cu,su,thr; static vector<f> tab; static vector<int> cap; // tab[cap][d1][d2][d3], classes 0..L+1 (0: does not reach the circle)
extern "C" void setup(int S_,int L_,const f*a,const f*u,const f*thr_,const int*cap_,const f*tab_){S=S_;L=L_;ca.resize(S);sa=cu=su=ca;for(int i=0;i<S;i++){ca[i]=cosf(a[i]);sa[i]=sinf(a[i]);cu[i]=cosf(u[i]);su[i]=sinf(u[i]);}thr.assign(thr_,thr_+L+1);cap.assign(cap_,cap_+S);int D=L+2;tab.assign(tab_,tab_+(L+1)*D*D*D);}
static void cls(f x,f y,int*w){const f*CA=ca.data(),*SA=sa.data(),*CU=cu.data(),*SU=su.data();static thread_local vector<f> v;v.resize(S);f*V=v.data();
  #pragma omp simd
  for(int s=0;s<S;s++){f X=CA[s]*x-SA[s]*y,Y=SA[s]*x+CA[s]*y;f b=rintf(Y/S3);Y-=b*S3;X-=b;X-=2*rintf(X/2);f m=0;
    #define T(dx,dy) {f p=X+(dx),q=Y+(dy);f d=2*(CU[s]*p+SU[s]*q)/(p*p+q*q+1e-9f);m=d>m?d:m;}
    T(0,0)T(2,0)T(-2,0)T(1,S3)T(-1,S3)T(3,S3)T(-3,S3)T(1,-S3)T(-1,-S3)T(3,-S3)T(-3,-S3)
    V[s]=m;w[s]=0;}
  for(int l=0;l<=L;l++){f h=thr[l];
    #pragma omp simd
    for(int s=0;s<S;s++)w[s]+=V[s]<=h;}}
static f val(const int*a,const int*b,const int*c){int D=L+2;f t=0;const f*Q=tab.data();const int*K=cap.data();
  #pragma omp simd reduction(+:t)
  for(int s=0;s<S;s++)t+=Q[((K[s]*D+a[s])*D+b[s])*D+c[s]];return t/S;}
extern "C" void t3(int m,const double*X,double*o){
  #pragma omp parallel for schedule(dynamic,64)
  for(int t=0;t<m;t++){static thread_local vector<int> w;w.resize(3*S);for(int j=0;j<3;j++)cls(X[6*t+2*j],X[6*t+2*j+1],&w[j*S]);o[t]=val(&w[0],&w[S],&w[2*S]);}}
// bilinear-in-(r,s), linear-in-angle hats: index and weights of u(r1,r2,theta)
static vector<f> RN,TN; extern "C" void nodes(int nr,const f*r,int nt,const f*t){RN.assign(r,r+nr);TN.assign(t,t+nt);}
static inline void loc(const vector<f>&N,f x,int&i,f&a){int n=N.size();if(x>=N[n-1]){i=n-2;a=1;return;}i=upper_bound(N.begin(),N.end(),x)-N.begin()-1;if(i<0)i=0;a=(x-N[i])/(N[i+1]-N[i]);if(a<0)a=0;}
extern "C" void hats(int m,const double*P,int*ix,double*w){int nr=RN.size(),nt=TN.size();
  #pragma omp parallel for
  for(int t=0;t<m;t++){const double*p=P+4*t;f r=hypot(p[0],p[1]),s=hypot(p[2],p[3]),c=(p[0]*p[2]+p[1]*p[3])/((double)r*s+1e-30);f th=acosf(min(1.f,max(-1.f,c)));int i,j,k;f a,b,g;loc(RN,r,i,a);loc(RN,s,j,b);loc(TN,th,k,g);
    for(int z=0;z<8;z++){int I=i+(z&1),J=j+((z>>1)&1),K=k+(z>>2);if(I<J)swap(I,J);ix[8*t+z]=(I*(I+1)/2+J)*nt+K;w[8*t+z]=((z&1)?a:1-a)*(((z>>1)&1)?b:1-b)*((z>>2)?g:1-g);}}}
static f ueval(const f*u,const double*X){double P[12]={X[0],X[1],X[2],X[3],X[0],X[1],X[4],X[5],X[2],X[3],X[4],X[5]};f v=0;int nt=TN.size();for(int q=0;q<3;q++){const double*p=P+4*q;f r=hypot(p[0],p[1]),s=hypot(p[2],p[3]),c=(p[0]*p[2]+p[1]*p[3])/((double)r*s+1e-30);f th=acosf(min(1.f,max(-1.f,c)));int i,j,k;f a,b,g;loc(RN,r,i,a);loc(RN,s,j,b);loc(TN,th,k,g);
    for(int z=0;z<8;z++){int I=i+(z&1),J=j+((z>>1)&1),K=k+(z>>2);if(I<J)swap(I,J);v+=u[(I*(I+1)/2+J)*nt+K]*((z&1)?a:1-a)*(((z>>1)&1)?b:1-b)*((z>>2)?g:1-g);}}return v;}
// climb: minimize T3 - (u12+u13+u23) from given triples; X in/out, o: value
extern "C" void climb(int m,double*X,double*o,const f*u,int steps,int seed,f rmax){
  #pragma omp parallel for schedule(dynamic,8)
  for(int t=0;t<m;t++){mt19937 g(seed*1000003+t);auto U=[&]{return (g()>>8)*(1.f/16777216);};vector<int> w(4*S);double*x=X+6*t;for(int j=0;j<3;j++)cls(x[2*j],x[2*j+1],&w[j*S]);f cur=val(&w[0],&w[S],&w[2*S])-ueval(u,x);
    for(int st=0;st<steps;st++){int j=g()%3;double y[6];memcpy(y,x,48);double r=hypot(y[2*j],y[2*j+1]),h=expf(-7*U())*max(.02,min(1.,r));y[2*j]+=h*2*(U()-.5);y[2*j+1]+=h*2*(U()-.5);double q=hypot(y[2*j],y[2*j+1]);if(q>rmax||q<2e-4)continue;cls(y[2*j],y[2*j+1],&w[3*S]);const int*p[3]={&w[0],&w[S],&w[2*S]};p[j]=&w[3*S];f v=val(p[0],p[1],p[2])-ueval(u,y);if(v<cur){cur=v;memcpy(x,y,48);memcpy(&w[j*S],&w[3*S],S*4);}}
    o[t]=cur;}}
// h3: for each triple and ring l (0..L-1) the mean over rays of the 10 count states (m,n) = (partners reaching the circle, reaching ring l), 0<=n<=m<=3; rings outside the hexagon skipped
extern "C" void h3(int M,const double*X,double*o){static const int id[4][4]={{0},{1,2},{3,4,5},{6,7,8,9}};
  #pragma omp parallel for schedule(dynamic,64)
  for(int t=0;t<M;t++){static thread_local vector<int> w;w.resize(3*S);for(int j=0;j<3;j++)cls(X[6*t+2*j],X[6*t+2*j+1],&w[j*S]);double*O=o+(size_t)t*L*10;fill(O,O+L*10,0.);
    for(int s=0;s<S;s++){int a=w[s],b=w[S+s],c=w[2*S+s],m=(a>0)+(b>0)+(c>0);for(int l=0;l<cap[s];l++){int n=(a>=l+2)+(b>=l+2)+(c>=l+2);O[l*10+id[m][n]]+=1;}}
    for(int i=0;i<L*10;i++)O[i]/=S;}}
