// strings of errors at T distances of one cell: runs cut where ALL are zero twice in a row; out: max over the T of |partial sum in the run| and of |total of the run| (placed at its end)
#include <cmath>
#include <algorithm>
extern "C" void reset3(long m,int T,int n,const float*e,float*dl,float*rs){ // e[t][str][i]
  #pragma omp parallel for
  for(long q=0;q<m;q++){float*d=dl+q*n,*r=rs+q*n;auto X=[&](int t,int i){return e[(size_t)(t*m+q)*n+i];};const float z=1e-5f;
    auto zero=[&](int i){for(int t=0;t<T;t++)if(fabsf(X(t,i%n))>=z)return false;return true;};int s=0;while(s<n&&!(zero(s)&&zero(s+1)))s++;
    for(int i=0;i<n;i++)d[i]=r[i]=0;static thread_local double D[64];for(int t=0;t<T;t++)D[t]=0;
    for(int i=0;i<n;i++){int p=(s+i)%n;if(zero(p)&&zero(p+1)){float M=0;for(int t=0;t<T;t++){M=std::max(M,(float)fabs(D[t]));D[t]=0;}r[p]=M;}else{float M=0;for(int t=0;t<T;t++){D[t]+=X(t,p);M=std::max(M,(float)fabs(D[t]));}d[p]=M;}}
    float M=0;for(int t=0;t<T;t++)M=std::max(M,(float)fabs(D[t]));r[(s+n-1)%n]+=M;}}
