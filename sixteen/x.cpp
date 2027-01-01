// x.cpp: pair kernels in the depths of both partners. For a base point k, a rotation and a direction u, partner j has a depth class d_j in 0..D-1
// (how far its region reaches along the ray, capped at the hexagon). phi_b = c_b + sum_j A_b(d_j) + sum_{j<l} B_b(d_j,d_l), b = direction bin.
// Build: g++ -O3 -march=native -ffast-math -fopenmp -shared -fPIC x.cpp -o x.so
#include <cmath>
#include <vector>
#include <cstring>
#include <random>
#include <algorithm>
#include <cstdint>
using namespace std; typedef float f; typedef int32_t I; static const f S3=1.7320508075688772f;
static int S,D,NB; static vector<f> ca,sa,cu,su,thr; static vector<I> cap,bin;
extern "C" void setup(int S_,int D_,int NB_,const f*a,const f*u,const f*thr_,const I*cap_,const I*bin_){S=S_;D=D_;NB=NB_;ca.resize(S);sa=ca;cu=ca;su=ca;for(int i=0;i<S;i++){ca[i]=cosf(a[i]);sa[i]=sinf(a[i]);cu[i]=cosf(u[i]);su[i]=sinf(u[i]);}thr.assign(thr_,thr_+D-1);cap.assign(cap_,cap_+S);bin.assign(bin_,bin_+S);}
static void cls(f x,f y,I*w){ // class = number of thresholds t (decreasing 1/rho) with 1/rho <= t
  const f*CA=ca.data(),*SA=sa.data(),*CU=cu.data(),*SU=su.data();static thread_local vector<f> v;v.resize(S);f*V=v.data();
  #pragma omp simd
  for(int s=0;s<S;s++){f X=CA[s]*x-SA[s]*y,Y=SA[s]*x+CA[s]*y;f b=rintf(Y/S3);Y-=b*S3;X-=b;X-=2*rintf(X/2);f m=0;
    #define T(dx,dy) {f p=X+(dx),q=Y+(dy);f d=2*(CU[s]*p+SU[s]*q)/(p*p+q*q+1e-9f);m=d>m?d:m;}
    T(0,0)T(2,0)T(-2,0)T(1,S3)T(-1,S3)T(3,S3)T(-3,S3)T(1,-S3)T(-1,-S3)T(3,-S3)T(-3,-S3)
    V[s]=m;w[s]=0;}
  for(int l=0;l<D-1;l++){f h=thr[l];
    #pragma omp simd
    for(int s=0;s<S;s++)w[s]+=V[s]<=h;}
  #pragma omp simd
  for(int s=0;s<S;s++)w[s]=min(w[s],cap[s]);
}
// features per set and bin: [weight, sum_j 1(d_j=d), sum_{j<l} 1({d_j,d_l}={d,e}) for d<=e], D + D(D+1)/2 + 1 numbers, mean over samples, sum over k
extern "C" void feat(int m,int n,const double*X,double*out){int NF=1+D+D*(D+1)/2;
  #pragma omp parallel for schedule(dynamic)
  for(int t=0;t<m;t++){const double*p=X+2*n*t;vector<I> c((size_t)n*S);double*O=out+(size_t)t*NB*NF;fill(O,O+NB*NF,0.);
    for(int k=0;k<n;k++){int q=0;for(int j=0;j<n;j++)if(j!=k)cls(p[2*j]-p[2*k],p[2*j+1]-p[2*k+1],&c[S*(q++)]);
      int h[64];for(int s=0;s<S;s++){fill(h,h+D,0);for(int j=0;j<n-1;j++)h[c[S*j+s]]++;double*o=O+bin[s]*NF;o[0]+=1;int z=1+D;
        for(int d=0;d<D;d++){int a=h[d];if(!a){z+=D-d;continue;}o[1+d]+=a;o[z++]+=a*(a-1)/2;for(int e=d+1;e<D;e++)o[z++]+=a*h[e];}}}
    for(int i=0;i<NB*NF;i++)O[i]/=S;}
}
// anneal: A[b][d], B[b][d][e] (symmetric), minimize the mean of phi (without c)
extern "C" void anneal(int m,int n,double*X,double*eo,const f*A,const f*B,int steps,f t0,f t1,f R,int seed,f dmin){
  vector<I> bo(S),bb(S);for(int s=0;s<S;s++){bo[s]=bin[s]*D;bb[s]=bin[s]*D*D;}
  #pragma omp parallel for schedule(dynamic)
  for(int t=0;t<m;t++){mt19937 g(seed*1000003+t);auto U=[&]{return (g()>>8)*(1.f/16777216);};
    vector<f> p(2*n),bp;for(int i=0;i<2*n;i++)p[i]=X[2*n*t+i];
    vector<I> c((size_t)n*n*S),nw(2*n*S);vector<f> acc(S);
    // contribution of partner class arrays: field of k = sum_l B(d, d_l)
    auto part=[&](const I*d,const I*base,int k,int i)->f{ // A(d)+sum_{l != k,i} B(d,d_l) with d_l = base[l]
      f tot=0;
      #pragma omp simd reduction(+:tot)
      for(int s=0;s<S;s++)tot+=A[bo[s]+d[s]];
      for(int l=0;l<n;l++)if(l!=k&&l!=i){const I*e=base+l*S;
        #pragma omp simd reduction(+:tot)
        for(int s=0;s<S;s++)tot+=B[bb[s]+d[s]*D+e[s]];}
      return tot;};
    f cur=0;for(int k=0;k<n;k++){for(int j=0;j<n;j++)if(j!=k)cls(p[2*j]-p[2*k],p[2*j+1]-p[2*k+1],&c[(k*n+j)*(size_t)S]);
      for(int j=0;j<n;j++)if(j!=k){const I*d=&c[(k*n+j)*(size_t)S];for(int s=0;s<S;s++){cur+=A[bo[s]+d[s]];}for(int l=0;l<j;l++)if(l!=k){const I*e=&c[(k*n+l)*(size_t)S];f a=0;for(int s=0;s<S;s++)a+=B[bb[s]+d[s]*D+e[s]];cur+=a;}}}
    cur/=S;f best=cur;bp=p;
    for(int st=0;st<steps;st++){f T=t0*powf(t1/t0,(f)st/steps);int i=g()%n;f x=p[2*i],y=p[2*i+1];f u=U();
      if(u<.72f){f h=expf(-7.6f*U());x+=h*(U()-.5f);y+=h*(U()-.5f);}
      else if(u<.8f){int j=g()%n;f a=6.2831853f*U(),d=U()<.6f?expf(-7.5f*U()):2.0005f;x=p[2*j]+d*cosf(a);y=p[2*j+1]+d*sinf(a);}
      else if(u<.94f){int a=g()%n,b=g()%n,d=g()%n;f h=.004f*U();x=p[2*a]+p[2*b]-p[2*d]+h*(U()-.5f);y=p[2*a+1]+p[2*b+1]-p[2*d+1]+h*(U()-.5f);}
      else {int j=g()%n,b=g()%n;f a=1.0471976f*(1+g()%2);f vx=p[2*b]-p[2*j],vy=p[2*b+1]-p[2*j+1];x=p[2*j]+cosf(a)*vx-sinf(a)*vy;y=p[2*j+1]+sinf(a)*vx+cosf(a)*vy;}
      if(x*x+y*y>R*R)continue;bool bad=false;for(int j=0;j<n;j++)if(j!=i&&hypotf(x-p[2*j],y-p[2*j+1])<dmin)bad=true;if(bad)continue;
      f de=0;for(int k=0;k<n;k++)if(k!=i){f dx=x-p[2*k],dy=y-p[2*k+1];cls(dx,dy,&nw[k*S]);const I*base=&c[k*n*(size_t)S];de+=part(&nw[k*S],base,k,i)-part(base+i*S,base,k,i);
        cls(-dx,-dy,&nw[(n+k)*S]);}
      const I*bi=&c[i*n*(size_t)S],*bn=&nw[n*S];for(int j=0;j<n;j++)if(j!=i){f a=0;const I*d=bn+j*S,*d0=bi+j*S;
        #pragma omp simd reduction(+:a)
        for(int s=0;s<S;s++)a+=A[bo[s]+d[s]]-A[bo[s]+d0[s]];
        for(int l=0;l<j;l++)if(l!=i){const I*e=bn+l*S,*e0=bi+l*S;
          #pragma omp simd reduction(+:a)
          for(int s=0;s<S;s++)a+=B[bb[s]+d[s]*D+e[s]]-B[bb[s]+d0[s]*D+e0[s]];}
        de+=a;}
      de/=S;f tot=cur+de;
      if(tot<=cur||U()<expf((cur-tot)/T)){p[2*i]=x;p[2*i+1]=y;cur=tot;for(int j=0;j<n;j++)if(j!=i){memcpy(&c[(j*n+i)*(size_t)S],&nw[j*S],S*4);memcpy(&c[(i*n+j)*(size_t)S],&nw[(n+j)*S],S*4);}
        if(cur<best){best=cur;bp=p;}}}
    for(int i=0;i<2*n;i++)X[2*n*t+i]=bp[i];eo[t]=best;}
}
// separation: maximize c + sum A(d) + sum B - val(max d) over multisets of size 1..nmax with max d >= dc (some partner reaches the circle); local search, many starts.
// A,B double for one bin; writes up to K best distinct count vectors into out (K x D), returns number
extern "C" int separate(int D_,const double*A,const double*B,double c,const double*val,int dc,int nmax,int starts,int seed,int K,I*out,double*vout){
  vector<pair<double,vector<I>>> R;
  #pragma omp parallel
  {vector<pair<double,vector<I>>> r;
  #pragma omp for schedule(dynamic,16)
  for(int t=0;t<starts;t++){mt19937 g(seed*7919+t);vector<I> h(D_,0);int top=dc+g()%(D_-dc);h[top]=1;int sz=g()%nmax,typ=1+g()%3;int ty[3];for(int&z:ty)z=g()%(top+1);for(int i=0;i<sz;i++)h[ty[g()%typ]]++;
    int tot=0;for(int d=0;d<D_;d++)tot+=h[d];vector<double> F(D_);
    auto ev=[&](const vector<I>&h){double v=c;int mx=-1;for(int d=0;d<D_;d++)if(h[d]){mx=d;v+=h[d]*A[d]+h[d]*(h[d]-1)*.5*B[d*D_+d];for(int e=0;e<d;e++)v+=h[d]*(double)h[e]*B[d*D_+e];}return mx<dc?-1e18:v-val[mx];};
    double cur=ev(h);for(;;){double b=cur+1e-12;int x=-2,y=-2;for(int d=-1;d<D_;d++){if(d>=0&&!h[d])continue;if(d<0&&tot>=nmax)continue;if(d>=0)h[d]--;for(int e=-1;e<D_;e++)if(e!=d){if(e>=0)h[e]++;double v=ev(h);if(v>b){b=v;x=d;y=e;}if(e>=0)h[e]--;}if(d>=0)h[d]++;}
      if(x==-2)break;if(x>=0)h[x]--,tot--;if(y>=0)h[y]++,tot++;cur=b;}
    r.push_back({cur,h});}
  #pragma omp critical
  R.insert(R.end(),r.begin(),r.end());}
  sort(R.begin(),R.end(),[](auto&a,auto&b){return a>b;});R.erase(unique(R.begin(),R.end()),R.end());int k=0;for(;k<K&&k<(int)R.size();k++){memcpy(out+k*D_,R[k].second.data(),D_*4);vout[k]=R[k].first;}return k;
}
