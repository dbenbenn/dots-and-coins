// acc.cpp: excess of the bound over the bilinear part of T at the corners of C cells, largest value per part of a T cell (grid.py _raises). Build: g++ -O3 -march=native -fopenmp -shared -fPIC -o acc.so acc.cpp
#include <vector>
#include <algorithm>
using namespace std; typedef float f; typedef long L;
// U [nI,nJ,2,2,nt] bound; wi [nI,2], wj [nJ,2] positions in the T cells; ii, jj T cells; TT [n,n,nt]; ti, tj rows of E; sa, sb [.,2] parts [from, to); E [rI ms, rJ ms, nt]
extern "C" void acc(L nI,L nJ,L nt,const f*U,const f*wi,const f*wj,const L*ii,const L*jj,const f*TT,L n,const L*ti,const L*tj,const L*sa,const L*sb,L rI,L rJ,L ms,f*E,int th){
  vector<f> m((size_t)nI*nJ*nt);
  #pragma omp parallel for num_threads(th) collapse(2) schedule(static)
  for(L i=0;i<nI;i++)for(L j=0;j<nJ;j++){f*o=&m[(i*nJ+j)*nt];for(L k=0;k<nt;k++)o[k]=-1e9f;const f*N[4];for(int c=0;c<4;c++)N[c]=TT+((ii[i]+c/2)*n+jj[j]+c%2)*nt;
    for(int c=0;c<4;c++){f a=wi[2*i+c/2],b=wj[2*j+c%2],w0=(1-a)*(1-b),w1=(1-a)*b,w2=a*(1-b),w3=a*b;const f*u=U+(((i*nJ+j)*4+c)*nt);
      #pragma omp simd
      for(L k=0;k<nt;k++){f v=u[k]-(w0*N[0][k]+w1*N[1][k]+w2*N[2][k]+w3*N[3][k]);o[k]=o[k]>v?o[k]:v;}}}
  #pragma omp parallel for num_threads(th) schedule(dynamic)
  for(L r=0;r<rI*ms;r++)for(L i=0;i<nI;i++){if(ti[i]!=r/ms||r%ms<sa[2*i]||r%ms>=sa[2*i+1])continue;
    for(L j=0;j<nJ;j++){const f*v=&m[(i*nJ+j)*nt];for(L q=sb[2*j];q<sb[2*j+1];q++){f*e=E+(r*rJ*ms+tj[j]*ms+q)*nt;
      #pragma omp simd
      for(L k=0;k<nt;k++)e[k]=e[k]>v[k]?e[k]:v[k];}}}
}
