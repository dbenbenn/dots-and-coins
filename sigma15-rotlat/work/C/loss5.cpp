#include "cell5.h"
#include <omp.h>
extern "C" void setK2(const D*k){ memcpy(K,k,sizeof K); setw(); }
extern "C" void hcell(int n,const D*p,D hx,D ha,D hz,D wb,int single,D*out){ OP.WB=wb; lt();
#pragma omp parallel for schedule(dynamic,64)
 for(int i=0;i<n;i++){ Aff q[3]; Aff R=Hcell(p[4*i],p[4*i+1],p[4*i+2],p[4*i+3],hx,hx,ha,hz,single,q); D*o=out+8*i; o[0]=R.c; for(int k=0;k<4;k++) o[1+k]=R.g[k]; o[5]=q[0].c;o[6]=q[1].c;o[7]=q[2].c; } }
extern "C" void setNE(int k){ OP.NE=k; }
extern "C" void setO(D tw,D tol){ OP.tw=tw; OP.tol=tol; }
