// target.cpp: what the checker needs of P at the nodes (a/Na, b/(2Na)): the bounds of all adjacent cells of the triangle. Rings at 0: x1 <= RI/1024 by thin cones.
#include "cellB.h"
#include <cstdio>
static const int RI=8;
static inline void mx(float&a,D b){ if(b>a) a=(float)b; }
extern "C" long target(int which,int Na,int NB,int a0,int a1,const D*w,D tol,int lmin,int lmax,int nc,float*T,D*ring){ { Par C; setw(C,w); } long ev=0; int st=std::max(a0,Na/1024*RI);
#pragma omp parallel for schedule(dynamic,1) reduction(+:ev)
  for(int a=st;a<a1;a++){ std::vector<float> L(NB+2,-1e9f),R(NB+2,-1e9f); D h=1./Na;
    for(int b=0;3*b<=2*(a+1)&&b<NB;b++){ D x=(a+.5)/Na,y=(b+.5)/(2.0*Na),A,X=0,Y=0;
      if(which){ ParB C; for(int l=0;l<3;l++) C.k[l]=w[6+l]; C.h1=h/2; C.h2=h/4; C.lmin=lmin; C.lmax=lmax; C.tol=tol; C.cone=false; A=cellB(C,x,y); ev+=C.ev; }
      else { Par C; setw(C,w); C.h1=h/2; C.h2=h/4; C.tolX=tol; C.lmin=lmin; C.lmax=lmax; cell4(C,x,y); A=C.A; X=C.X*C.h1; Y=C.Y*C.h2; ev+=C.ev; }
      mx(L[b],A-X-Y); mx(R[b],A+X-Y); mx(L[b+1],A-X+Y); mx(R[b+1],A+X+Y); }
    #pragma omp critical
    for(int b=0;b<=NB;b++){ mx(T[(size_t)(a-a0)*(NB+1)+b],L[b]); mx(T[(size_t)(a+1-a0)*(NB+1)+b],R[b]); } }
  if(a0==0) for(int i=0;i<RI;i++){ D m=-1e9; for(int j=0;j<nc;j++){ D x0=i/1024.,x1=(i+1)/1024.,k0=j/(3.*nc),k1=(j+1)/(3.*nc),y0=x0*k0,y1=x1*k1,v;
      if(which){ ParB C; for(int l=0;l<3;l++) C.k[l]=w[6+l]; C.h1=(x1-x0)/2; C.h2=(y1-y0)/2; C.lmin=lmin; C.lmax=lmax; C.tol=tol; C.cone=true; C.k0=k0; C.k1=k1; C.ex=x1; v=cellB(C,(x0+x1)/2,(y0+y1)/2); ev+=C.ev; }
      else { Par C; setw(C,w); C.h1=(x1-x0)/2; C.h2=(y1-y0)/2; C.cone=true; C.k0=k0; C.k1=k1; C.ex=x1; C.tolX=tol; C.lmin=lmin; C.lmax=lmax; cell4(C,(x0+x1)/2,(y0+y1)/2); v=C.A+fabs(C.X)*C.h1+fabs(C.Y)*C.h2; ev+=C.ev; } m=std::max(m,v); }
    ring[i]=m; int s=Na/1024; for(int a=i*s;a<=(i+1)*s;a++) for(int b=0;3*b<=2*(i+1)*s+2;b++) mx(T[(size_t)a*(NB+1)+b],m); }
  return ev; }
