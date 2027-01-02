#include "/home/claude/claude/disk42-search/fifteen/rotlat/C/cell8.h"
#include <cstdio>
#include <cstdlib>
int main(int argc,char**argv){ D K[9]={149772,81521,-172,149054,83193,-1733,129379,76848,-23820}; for(D&k:K) k/=1048576; setK8(K); O8={.01,1e-3,.125,1.3};
 D x=atof(argv[1]),y=atof(argv[2]),a=atof(argv[3]),z=atof(argv[4]),h=atof(argv[5]); D hx=h,hy=h,ha=h/z,hz=h; D c=cos(a),s=sin(a); D rho=.5*(z+hz)*ha*ha+ha*hz; TM X1{x,{hx,0,0,0},0},X2{y/S3,{0,hy/S3,0,0},0},W1{z*c,{0,0,-z*s*ha,c*hz},rho},W2{z*s/S3,{0,0,z*c*ha/S3,s*hz/S3},rho/S3}; TM Z{z,{0,0,0,hz},0},ZZ=sqr(Z);
  static Par PX,PW,PM,PY; auto mk=[&](Par&P,TM p1,TM p2,int sg){ D u=p1.c,v=p2.c,u0=u,v0=v; red8(u,v); int z0=-1; if(sg&&z>1.5) for(int k=0;k<7;k++) if(fabs(u+LX8[k]-u0)<1e-9&&fabs(v+LY8[k]-v0)<1e-9) z0=k; p1.c=u; p2.c=v; mkpar(P,p1,p2,z0,z-hz>=2-1e-12?0:&ZZ); };
  mk(PX,X1,X2,0); mk(PW,W1,W2,1); mk(PM,(-1)*W1,(-1)*W2,1); mk(PY,X1-W1,X2-W2,0);
  for(int cn=0;cn<3;cn++) for(int k=0;k<12;k++){ TM R=cst(0); const Par&A=cn==0?PX:cn==1?PY:PX; const Par&B=cn==0?PW:cn==1?PM:PY; corner8(A,B,k,R); printf("%d %d %.6f\n",cn,k,KU3*(R.c+R.r)); } }
