#include "cellB.h"
extern "C" void cellB_(D x,D y,D h1,D h2,const D*w,int lmin,int lmax,D tol,D gp,D*o){ ParB C; for(int l=0;l<3;l++) C.k[l]=w[6+l]; C.h1=h1; C.h2=h2; C.lmin=lmin; C.lmax=lmax; C.tol=tol; C.cone=false; C.gp=gp; o[0]=cellB(C,x,y); o[1]=C.ev; }
