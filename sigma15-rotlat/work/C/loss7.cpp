#include "cell7.h"
#include <cstdio>
extern "C" void setK7(const D*k){ memcpy(K,k,sizeof K); init7(); }
extern "C" void setO7(D tol,int wmin){ O7.tol=tol; O7.wmin=wmin; }
extern "C" void hcell7(int n,const D*p,D hx,D ha,D hz,int single,D*out){ for(int i=0;i<n;i++){ Out R=Hcell7(p[4*i],p[4*i+1],p[4*i+2],p[4*i+3],hx,hx,ha,hz,single); D*o=out+5*i; o[0]=R.c; D c=cos(p[4*i+2]),s=sin(p[4*i+2]); for(int k=0;k<4;k++) o[1+k]=R.g.a[k]; } }
extern "C" void stat7(D*o){ o[0]=NEV;o[1]=NBIN; for(int i=0;i<8;i++) o[2+i]=NF[i]; NEV=NBIN=0; memset(NF,0,sizeof NF); }
extern "C" void setKT(D k){ KT=k; }
