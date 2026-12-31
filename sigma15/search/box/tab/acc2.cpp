// acc2.cpp: as acc2.cpp, with a loss V [nI, nJ, 2, nt-1] per angle cell (first distance's end); result per angle cell. excess of the bound over the bilinear part of T at the corners of C cells, largest value per part of a T cell (grid.py _raises). Build: g++ -O3 -march=native -fopenmp -shared -fPIC -o acc2.so acc2.cpp
#include <vector>
#include <algorithm>
using namespace std; typedef float f; typedef long L;
// U [nI,nJ,2,2,nt] bound; wi [nI,2], wj [nJ,2] positions in the T cells; ii, jj T cells; TT [n,n,nt]; ti, tj rows of E; sa, sb [.,2] parts [from, to); E [rI ms, rJ ms, nt]
extern "C" void acc(L nI,L nJ,L nt,const f*U,const f*V,const f*cap,const f*wi,const f*wj,const L*ii,const L*jj,const f*TT,L n,const L*ti,const L*tj,const L*sa,const L*sb,L rI,L rJ,L ms,f*E,int th){L nc=nt-1;
  vector<f> m((size_t)nI*nJ*nc);
  #pragma omp parallel for num_threads(th) collapse(2) schedule(static)
  for(L i=0;i<nI;i++)for(L j=0;j<nJ;j++){f*o=&m[(i*nJ+j)*nc];static thread_local vector<f> t;t.resize(nt);f*w=t.data();for(L k=0;k<nc;k++)o[k]=-1e9f;static thread_local vector<f> t2;t2.assign(nc,-1e9f);f*o2=t2.data();const f cp=cap[i*nJ+j];const f*N[4];for(int c=0;c<4;c++)N[c]=TT+((ii[i]+c/2)*n+jj[j]+c%2)*nt;
    for(int c=0;c<4;c++){f a=wi[2*i+c/2],b=wj[2*j+c%2],w0=(1-a)*(1-b),w1=(1-a)*b,w2=a*(1-b),w3=a*b;const f*u=U+(((i*nJ+j)*4+c)*nt),*l=V+(((i*nJ+j)*2+c/2)*nc);
      #pragma omp simd
      for(L k=0;k<nt;k++)w[k]=u[k]-(w0*N[0][k]+w1*N[1][k]+w2*N[2][k]+w3*N[3][k]);
      #pragma omp simd
      for(L k=0;k<nc;k++){f v=(w[k]>w[k+1]?w[k]:w[k+1])+l[k];o[k]=o[k]>v?o[k]:v;}
      // the bound without products: the pair term is at most cap
      #pragma omp simd
      for(L k=0;k<nt;k++)w[k]=cp-(w0*N[0][k]+w1*N[1][k]+w2*N[2][k]+w3*N[3][k]);
      #pragma omp simd
      for(L k=0;k<nc;k++){f v=w[k]>w[k+1]?w[k]:w[k+1];o2[k]=o2[k]>v?o2[k]:v;}}
    for(L k=0;k<nc;k++)o[k]=o[k]<o2[k]?o[k]:o2[k];}
  #pragma omp parallel for num_threads(th) schedule(dynamic)
  for(L r=0;r<rI*ms;r++)for(L i=0;i<nI;i++){if(ti[i]!=r/ms||r%ms<sa[2*i]||r%ms>=sa[2*i+1])continue;
    for(L j=0;j<nJ;j++){const f*v=&m[(i*nJ+j)*nc];for(L q=sb[2*j];q<sb[2*j+1];q++){f*e=E+(r*rJ*ms+tj[j]*ms+q)*nc;
      #pragma omp simd
      for(L k=0;k<nc;k++)e[k]=e[k]>v[k]?e[k]:v[k];}}}
}
