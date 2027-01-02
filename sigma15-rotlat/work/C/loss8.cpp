#include "cell8.h"
extern "C" void setK(const D*k){ setK8(k); }
extern "C" void setO(D tol,D wmin,D wmax,D kt){ O8={tol,wmin,wmax,kt}; }
extern "C" void hcell8(int n,const D*p,D hx,D ha,D hz,int single,D*out){ for(int i=0;i<n;i++){ TM R=Hcell8(p[4*i],p[4*i+1],p[4*i+2],p[4*i+3],hx,hx,ha,hz,single); D*o=out+6*i; o[0]=R.c; for(int k=0;k<4;k++) o[1+k]=R.l[k]; o[5]=R.r; } }
extern "C" void stat8(D*o){ o[0]=NS;o[1]=NP; for(int i=0;i<8;i++) o[2+i]=NF8[i]; NS=NP=0; memset(NF8,0,sizeof NF8); }
