// proto.cpp: prototype of the scans in double. usage: proto one FILE r0 r1 h | proto pair S FILE0 FILE1 z0 z1 r0 r1 h nphi sphi st
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>
#include <map>
#include <algorithm>
#include <chrono>
using namespace std; typedef double D; const D U=1/16777216.;
struct S1{D c0=0; vector<D> k,c;}; struct S2{D c0=0; vector<int> N; vector<D> k; int M=0; vector<vector<D>> c;}; // c[m][i]
D wn(int N){return 2*M_PI*sqrt(N/12.);}
S1 r1(const char*f){S1 s; FILE*F=fopen(f,"r"); long N,c; while(fscanf(F,"%ld %ld",&N,&c)==2) if(N==0) s.c0=c*U; else {s.k.push_back(wn(N)); s.c.push_back(c*U);} fclose(F); return s;}
S2 r2(const char*f){S2 s; FILE*F=fopen(f,"r"); long N,m,c; map<int,map<int,D>> a; while(fscanf(F,"%ld %ld %ld",&N,&m,&c)==3) if(N==0) s.c0=c*U; else {a[N][m]=c*U; s.M=max<int>(s.M,m);} fclose(F);
  s.c.assign(s.M+1,{}); for(auto&e:a){ s.N.push_back(e.first); s.k.push_back(wn(e.first)); for(int m=0;m<=s.M;m++) s.c[m].push_back(e.second.count(m)?e.second[m]:0);} return s;}
static inline D bj0(D x){return j0(x);} static inline D bj1(D x){return j1(x);}
const D A=.7985;
void env(const S1&s,D r,D*o){o[0]=o[1]=o[2]=0; for(size_t i=0;i<s.k.size();i++){D a=fabs(s.c[i])*A/sqrt(s.k[i]*r); o[0]+=a;o[1]+=a*s.k[i];o[2]+=a*s.k[i]*s.k[i];}}
void env2(const S2&s,D r,D*o){for(int j=0;j<4;j++)o[j]=0; for(size_t i=0;i<s.k.size();i++){ D sum=0; for(int m=0;m<=s.M;m++)sum+=fabs(s.c[m][i]); D a=A/sqrt(s.k[i]*r); o[0]+=sum*a;o[1]+=sum*a*s.k[i];o[2]+=sum*a*s.k[i]*s.k[i];
   D b=0; for(int p=0;p<360;p++){ D x=0,y=0; for(int m=0;m<=s.M;m++){ D c=s.c[m][i]*cos(m*p*M_PI/180); switch(m&3){case 0:x+=c;break;case 1:y+=c;break;case 2:x-=c;break;default:y-=c;} } b=max(b,hypot(x,y)); } o[3]+=a*b; } }
int main(int n,char**v){ auto t0=chrono::steady_clock::now(); auto T=[&]{return chrono::duration<D>(chrono::steady_clock::now()-t0).count();};
  if(!strcmp(v[1],"one")){ S1 s=r1(v[2]); D a=atof(v[3]),b=atof(v[4]),h=atof(v[5]),e[3]; for(D r:{56.,100.,200.,500.,1000.,4000.}){env(s,r,e); printf("r %g: envelope %.3f d1 %.1f d2 %.0f\n",r,e[0],e[1],e[2]);}
    D L=a; while(L<b){ D Lr=min(b,L*1.15),mx=-99,at=0,d2=0; for(D r=L;r<Lr;r+=h){D f=s.c0,g=0; for(size_t i=0;i<s.k.size();i++){D x=s.k[i]*r,y=s.c[i]*bj0(x); f+=y; g+=y*s.k[i]*s.k[i];} if(f>mx)mx=f,at=r; d2=max(d2,fabs(g));} env(s,L,e); printf("[%.1f,%.1f] sup %.4f at %.4f  true |f''| %.0f, bound %.0f  err(h) %.4f  c0+env %.3f\n",L,Lr,mx,at,d2,e[2],e[2]*h*h/8,s.c0+e[0]); L=Lr; } printf("%.1fs\n",T()); return 0; }
  S1 s=r1(v[2]); S2 p[2]={r2(v[3]),r2(v[4])}; D z0=atof(v[5]),z1=atof(v[6]),r0=atof(v[7]),R1=atof(v[8]),h=atof(v[9]); int np=atoi(v[10]),sp=atoi(v[11]),st=atoi(v[12]); D e[3],f[4];
  for(D r:{56.,100.,200.,500.,1000.,4000.,16000.}){env(s,r,e); env2(p[0],r,f); printf("r %g: S env %.3f d1 %.1f d2 %.0f; P sum env %.3f d1 %.1f d2 %.0f, max phi env %.3f; 2S+P-c0 total %.3f (c0 sum %.3f)\n",r,e[0],e[1],e[2],f[0],f[1],f[2],f[3],2*e[0]+f[3],2*s.c0+p[0].c0);}
  D hS=1/1024.; int nS=(R1+z1+1-55)/hS; vector<D> tS(nS); for(int j=0;j<nS;j++){D r=55+j*hS,g=s.c0; for(size_t i=0;i<s.k.size();i++) g+=s.c[i]*bj0(s.k[i]*r); tS[j]=g;} printf("S table %.1fs\n",T());
  int M=p[0].M; size_t K=p[0].k.size(); vector<D> cosm((M+1)*(np+1)); for(int i=0;i<=np;i++)for(int m=0;m<=M;m++) cosm[i*(M+1)+m]=cos(m*(M_PI/2*.98+i*(M_PI/2*1.02)/np));
  D L=r0; D tg=0; while(L<R1){ D Lr=min(R1,L*1.15),mx=-99,ar=0,ap=0,m2p=0,mS=-99,mP=-99,hist[6]={0}; long cnt=0; for(D r=L;r<Lr;r+=h){ D G[2][64]={{0}}; D tt=T();
      vector<D> a(K),b(K),x(K); for(size_t i=0;i<K;i++){x[i]=p[0].k[i]*r;a[i]=bj0(x[i]);b[i]=bj1(x[i]);} for(int m=0;m<=M;m++){ D g0=0,g1=0; const D*c0=&p[0].c[m][0],*c1=&p[1].c[m][0]; for(size_t i=0;i<K;i++){g0+=c0[i]*a[i];g1+=c1[i]*a[i];} G[0][m]=g0;G[1][m]=g1; for(size_t i=0;i<K;i++){D t=2*(m+1)/x[i]*b[i]-a[i]; a[i]=b[i]; b[i]=t;} } tg+=T()-tt;
      D mm=0; for(int m=0;m<=M;m++) mm+=m*m*fabs(G[0][m]); m2p=max(m2p,mm); D sr=tS[(int)((r-55)/hS+.5)]; mS=max(mS,sr); D rm=-99; vector<D> P0(np+1),P1(np+1); for(int i=0;i<=np;i++){D x0=p[0].c0,x1=p[1].c0; for(int m=0;m<=M;m++){x0+=G[0][m]*cosm[i*(M+1)+m]; x1+=G[1][m]*cosm[i*(M+1)+m];} P0[i]=x0;P1[i]=x1;mP=max(mP,x0);}
      for(int i=0;i<np;i++)for(int q=0;q<sp;q++){ D w=(D)q/sp,ph=M_PI/2*.98+(i+w)*(M_PI/2*1.02)/np,cp=cos(ph); D a0=P0[i]*(1-w)+P0[i+1]*w,a1=P1[i]*(1-w)+P1[i+1]*w; for(int t=0;t<=st;t++){ D tt=(D)t/st,z=z0+(z1-z0)*tt,rr=sqrt(r*r+z*z-2*r*z*cp); if(rr<56)continue; D F=sr+tS[(int)((rr-55)/hS+.5)]+a0*(1-tt)+a1*tt; rm=max(rm,F); if(F>mx)mx=F,ar=r,ap=ph; } }
      cnt++; for(int j=0;j<6;j++) if(rm>9+.5*j) hist[j]++; }
    env(s,L,e); env2(p[0],L,f); D dph=M_PI/2*1.02/np; printf("[%.1f,%.1f] sup %.4f at r %.3f phi %.3f; sup S %.3f P %.3f sep %.3f; err r: S %.4f P %.4f; phi: P %.4f (sum m^2|G| %.0f) S' %.4f; z %.4f; env %.3f; frac>9+.5j:",L,Lr,mx,ar,ap,mS,mP,2*mS+mP,e[2]*h*h/8,f[2]*h*h/8,m2p*dph*dph/8,m2p,(z1*z1*e[2]+1.2*z1*e[1])*pow(dph/sp,2)/8,e[2]*pow((z1-z0)/st,2)/8,2*s.c0+p[0].c0+2*e[0]+f[3]); for(int j=0;j<6;j++)printf(" %.2f",hist[j]/cnt); printf("  %.0fs (G %.0f)\n",T(),tg); fflush(stdout); L=Lr; } }
