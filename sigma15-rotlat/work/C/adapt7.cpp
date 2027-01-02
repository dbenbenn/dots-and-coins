// adapt7.cpp: adaptive check P >= H on sampled base cells with the cells of cell7.h; split by lookahead (LOOK=1) or by a rule
#include "cell7.h"
#include <cstdio>
#include <omp.h>
extern "C" void setK2(const D*k){ memcpy(K,k,sizeof K); init7(); }
static D WG[4]={1,.5}; extern "C" void setW(D p){ WG[1]=p; }

struct Poly{ int d; const D*c; 
 void ev(const D*u,D*v,D*g,D*h)const{ int n=d+1; D X[3][3][8]; for(int k=0;k<3;k++){ D p=1; for(int i=0;i<n;i++){ X[k][0][i]=p; p*=u[k]; } for(int i=0;i<n;i++){ X[k][1][i]=i?i*X[k][0][i-1]:0; X[k][2][i]=i>1?i*(i-1)*X[k][0][i-2]:0; } }
  D t=u[3]; *v=0; for(int i=0;i<4;i++)g[i]=0; for(int i=0;i<16;i++)h[i]=0;
  for(int a=0;a<n;a++)for(int b=0;b<n;b++)for(int e=0;e<n;e++){ const D*q=c+2*((a*n+b)*n+e); D q0=q[0]*(1-t)+q[1]*t,q1=q[1]-q[0];
   #define PR(i,j,k) (X[0][i][a]*X[1][j][b]*X[2][k][e])
   *v+=q0*PR(0,0,0); g[0]+=q0*PR(1,0,0); g[1]+=q0*PR(0,1,0); g[2]+=q0*PR(0,0,1); g[3]+=q1*PR(0,0,0);
   h[0]+=q0*PR(2,0,0); h[5]+=q0*PR(0,2,0); h[10]+=q0*PR(0,0,2); h[1]+=q0*PR(1,1,0); h[2]+=q0*PR(1,0,1); h[6]+=q0*PR(0,1,1); h[3]+=q1*PR(1,0,0); h[7]+=q1*PR(0,1,0); h[11]+=q1*PR(0,0,1); } } };
struct Ctx{ D x,y,a,z0,dz,hx,ha,eps; int single,maxd,look; Poly P; D nodes,fail,vol; D lev[64]; D evals,worst,nv,sl; };
static D bound(Ctx&C,const D*u,const D*h,D*part){ // sup of H - P
  C.evals++; D v,G[4],H[16]; C.P.ev(u,&v,G,H); D z=C.z0+u[3]*C.dz; Out o=Hcell7(C.x+u[0]*C.hx,C.y+u[1]*C.hx,C.a+u[2]*C.ha,z,h[0]*C.hx,h[1]*C.hx,h[2]*C.ha,h[3]*C.dz,C.single); struct{ D c,g[4]; } R; D a=C.a+u[2]*C.ha,ca=cos(a),sa=sin(a),hz=h[3]*C.dz,ha=h[2]*C.ha,rho=.5*(z+hz)*ha*ha+ha*hz; R.c=o.c+rho*(fabs(o.g.a[2])+fabs(o.g.a[3])/S3); R.g[0]=o.g.a[0]*h[0]*C.hx; R.g[1]=o.g.a[1]*h[1]*C.hx/S3; R.g[2]=ha*z*(-sa*o.g.a[2]+ca*o.g.a[3]/S3); R.g[3]=hz*(ca*o.g.a[2]+sa*o.g.a[3]/S3);
  R.c-=v+C.eps; for(int i=0;i<4;i++) R.g[i]-=G[i]*h[i]; D q=0; for(int i=0;i<4;i++){ q+=.5*std::max(0.,-H[5*i])*h[i]*h[i]; for(int j=i+1;j<4;j++) q+=fabs(H[4*i+j])*h[i]*h[j]; } 
  D r=R.c+q; for(int i=0;i<4;i++) r+=fabs(R.g[i]); if(part){ for(int i=0;i<4;i++) part[i]=fabs(R.g[i]); } return r; }
static void rec(Ctx&C,const D*u,const D*h,int dep,D w,D val){ C.nodes++; C.lev[dep]++; if(val<=0) return; if(dep>=C.maxd){ C.fail++; C.vol+=w; D hh[4]={1e-9,1e-9,1e-9,1e-9}; D v=bound(C,u,hh,0); if(v>C.worst) C.worst=v; if(v>0) C.nv++; C.sl+=val-v; return; }
  D z=C.z0+u[3]*C.dz,sz[4]={h[0]*C.hx,h[1]*C.hx,h[2]*C.ha*z,h[3]*C.dz}; D mx=*std::max_element(sz,sz+4); { D ca=cos(C.a+u[2]*C.ha),sa=sin(C.a+u[2]*C.ha),X0=C.x+u[0]*C.hx,Y0=C.y+u[1]*C.hx; V2 xx{X0,Y0/S3},ww{z*ca,z*sa/S3},yy{xx.x-ww.x,xx.y-ww.y}; D e=sz[0]+sz[1]+sz[2]+sz[3]; auto R=[&](V2 p){ V2 q=red(p); return 1/std::max(sqrt(ip(q,q)),.5*e)-0; }; D rx=pow(R(xx),WG[1]),rw=pow(R(ww),WG[1]),ry=C.single?0:pow(R(yy),WG[1]); sz[0]*=rx+ry; sz[1]*=rx+ry; sz[2]*=(rw+ry)*WG[0]; sz[3]*=rw+ry; } mx=*std::max_element(sz,sz+4); int bo=(int)(std::max_element(sz,sz+4)-sz),bb=-1; D bs=1e99,b1=0,b2=0; 
  for(int b=0;b<4;b++){ if(C.look?sz[b]<mx/6:b!=bo) continue; D h2[4]={h[0],h[1],h[2],h[3]},u1[4]={u[0],u[1],u[2],u[3]},u2[4]={u[0],u[1],u[2],u[3]}; h2[b]/=2; u1[b]-=h2[b]; u2[b]+=h2[b]; D p1=bound(C,u1,h2,0),p2=bound(C,u2,h2,0); D s=std::max(p1,0.)+std::max(p2,0.); if(s<bs){ bs=s;bb=b;b1=p1;b2=p2; } if(!C.look) break; }
  D h2[4]={h[0],h[1],h[2],h[3]},u1[4]={u[0],u[1],u[2],u[3]},u2[4]={u[0],u[1],u[2],u[3]}; h2[bb]/=2; u1[bb]-=h2[bb]; u2[bb]+=h2[bb]; rec(C,u1,h2,dep+1,w/2,b1); rec(C,u2,h2,dep+1,w/2,b2); }
static D WST[1<<20][3];
extern "C" void worst(int n,D*o){ memcpy(o,WST,n*24); }
extern "C" void adapt7(int n,const D*cen,const D*poly,int d,D z0,D dz,D hx,D ha,D eps,int single,int maxd,int look,D wg,D tol,D*out,D*lev){ init7(); WG[0]=wg; O7.tol=tol;
 #pragma omp parallel for schedule(dynamic,1)
 for(int i=0;i<n;i++){ Ctx C; memset(&C,0,sizeof C); C.x=cen[3*i];C.y=cen[3*i+1];C.a=cen[3*i+2];C.z0=z0;C.dz=dz;C.hx=hx;C.ha=ha;C.eps=eps;C.single=single;C.maxd=maxd;C.look=look;C.P=Poly{d,poly+(size_t)i*2*(d+1)*(d+1)*(d+1)}; D u[4]={0,0,0,.5},h[4]={1,1,1,.5}; D v=bound(C,u,h,0); C.worst=-99; rec(C,u,h,0,1,v); WST[i][0]=C.worst; WST[i][1]=C.nv; WST[i][2]=C.sl; out[4*i]=C.nodes;out[4*i+1]=C.fail;out[4*i+2]=C.evals;out[4*i+3]=C.vol;
 #pragma omp critical
 for(int j=0;j<64;j++) lev[j]+=C.lev[j]; } }
