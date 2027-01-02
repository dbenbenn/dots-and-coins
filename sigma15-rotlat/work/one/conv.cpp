#include "conv.h"
extern "C" void run(const D*w,const D*k,const D*X,long n,D h1,D h2,D tol,int lmin,int lmax,int which,D*out,D*st){ setw(w,k); long ev=0; D ls[8]={0},ac[8]={0};
#pragma omp parallel for schedule(dynamic,16) reduction(+:ev,ls,ac)
 for(long i=0;i<n;i++){ Cx C; C.x=X[2*i]; C.y=X[2*i+1]; C.h1=h1; C.h2=h2; C.tol=tol; C.lmin=lmin; C.lmax=lmax; for(int q=0;q<12;q++) which?recB(C,q,0,0,127):recS(C,q,0,0,127); for(int c=0;c<4;c++) out[4*i+c]=C.S[c]; ev+=C.ev; for(int c=0;c<8;c++) ls[c]+=C.ls[c],ac[c]+=C.ac[c]; } st[0]=ev; for(int c=0;c<8;c++) st[1+c]=ls[c],st[9+c]=ac[c]; }
extern "C" void br(const D*w,const D*k,const D*X,long n,long nt,D*S,D*B){ setw(w,k);
#pragma omp parallel for schedule(dynamic,4)
 for(long i=0;i<n;i++) brute(X[2*i],X[2*i+1],nt,S[i],B[i]); }
