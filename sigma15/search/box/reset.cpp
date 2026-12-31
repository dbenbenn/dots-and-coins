#include <cmath>
extern "C" void reset(int m,int n,const float*e,double*dl,double*rs){
  #pragma omp parallel for
  for(int t=0;t<m;t++){const float*x=e+(size_t)t*n;int s=0;while(s<n&&!(fabsf(x[s])<1e-6f&&fabsf(x[(s+1)%n])<1e-6f))s++;double D=0,L=0,R=0;for(int i=0;i<n;i++){float v=x[(s+i)%n],w=x[(s+i+1)%n];if(fabsf(v)<1e-6f&&fabsf(w)<1e-6f){R+=fabs(D);D=0;}else{D+=v;L+=fabs(D);}}R+=fabs(D);dl[t]=L/n;rs[t]=R/n;}}
