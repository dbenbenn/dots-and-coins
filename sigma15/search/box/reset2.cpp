#include <cmath>
#include <algorithm>
extern "C" void reset2(long m,int n,const float*e,float*dl,float*rs){ // strings: |cumulative error|, and the leftover placed where the piece ends
  #pragma omp parallel for
  for(long t=0;t<m;t++){const float*x=e+t*n;float*d=dl+t*n,*r=rs+t*n;const float z=1e-5f;int s=0;while(s<n&&!(fabsf(x[s])<z&&fabsf(x[(s+1)%n])<z))s++;double D=0;for(int i=0;i<n;i++){int p=(s+i)%n;float v=x[p],w=x[(p+1)%n];if(fabsf(v)<z&&fabsf(w)<z){r[p]=fabs(D);D=0;}else{D+=v;d[p]=fabs(D);}}r[(s+n-1)%n]+=fabs(D);}}
