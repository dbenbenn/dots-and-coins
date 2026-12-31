// strs.cpp: the strings of exact/units.cpp + exact/pair.py (strings, strings2, rounding to Q bits), same formulas, arcs evaluated in vectors, arrays touched only where a unit acts.
// Library: cellstr(...) = all strings of one cell of distances and one direction bin, as integers in units 2^-Q. Program: strs CELLS.txt OUT.bin f-independent settings: na nu ns far threads [P DM Q]; CELLS.txt has lines "a b".
// OUT.bin: records [strings][12 fields][na] int16, one per cell, in the order of the list; OUT.bin.done: one byte per finished cell (restart continues). String list: slist().
// Fields: 0 m0, 1 m1, 2 dl, 3 gr0, 4 gr, 5 rs, 6 up, 7 w, 8 w3, 9 va, 10 w of the turned partner, 11 w3 of the turned partner.
// Build: g++ -O3 -ffast-math -march=native -fopenmp -o strs strs.cpp ; library: add -shared -fPIC -o strs.so
#include <cmath>
#include <vector>
#include <array>
#include <algorithm>
#include <cstring>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <unistd.h>
#include <fcntl.h>
#include <sys/stat.h>
#include <omp.h>
#include <string>
using namespace std; typedef double D; static const D S3=1.7320508075688772,TP=2*M_PI,TI=1/TP; static const int NF=13;
static D TOL=1e-3,SF=1.3; static int DND=3; static bool CEN=true; /* centered: the cumulative digits are shifted by the middle of their error between the nodes (environment CEN=1) */ static D TV[3]={.5,.5,.5}; /* covariance form of D: fields 8 and 11 hold the standard deviation of D + t N (environment TV) */ static D TE[3]={0,0,0}; // string of type 0 is D + t N = M - (1-t) N, t per band (environment TE=t0,t1,t2; default D)
 extern "C" void settol(double t){TOL=t;} extern "C" void setsf(double t){SF=t;}
static const int NPT=24,MP=17; // direction-level points of a box: 0..8 = 3 x 3, 9..16 = half points, padded to 24; at most 2P+1 = 17 distances
struct Pts{alignas(64) D q[NPT],cu[NPT],su[NPT];int np;};
struct Row{alignas(64) D s[NPT],e[NPT];alignas(64) D k[NPT];}; // k: 0 none, 1 arc, 2 circle
struct Disk{D x,y;};
struct Geo{alignas(64) D R[NPT],f[NPT],q2[NPT];};
static inline void geo(const Pts&p,const Disk&d,Geo&g,int n){
  #pragma omp simd
  for(int i=0;i<n;i++){D x=d.x+p.q[i]*p.cu[i],y=d.y+p.q[i]*p.su[i];g.q2[i]=p.q[i]*p.q[i];g.R[i]=sqrt(x*x+y*y);g.f[i]=atan2(y,x);}}
static inline void row(const Geo&g,D r,Row&o,int a,int n){
  #pragma omp simd
  for(int i=a;i<n;i++){D c=(r*r+g.R[i]*g.R[i]-g.q2[i])/(2*r*g.R[i]);D k=c>=1?0.:c<=-1?2.:1.;c=c>1?1:c;c=c<-1?-1:c;D h=atan2(sqrt((1-c)*(1+c)),c);o.s[i]=g.f[i]-h;o.e[i]=g.f[i]+h;o.k[i]=k;}}
static inline void lensrow(const Row&A,const Row&B,Row&o,int a,int n){
  #pragma omp simd
  for(int i=a;i<n;i++){D d=TP*rint((A.s[i]+A.e[i]-B.s[i]-B.e[i])*(.5*TI)),bs=B.s[i]+d,be=B.e[i]+d,s=A.s[i]>bs?A.s[i]:bs,e=A.e[i]<be?A.e[i]:be,m=(s+e)/2;bool no=(A.k[i]==0)|(B.k[i]==0)|(e<=s);D s1=no?m:s,e1=no?m:e,k=no?0.:1.;
    bool a2=A.k[i]==2,b2=B.k[i]==2;s1=b2?A.s[i]:s1;e1=b2?A.e[i]:e1;k=b2?A.k[i]:k;o.s[i]=a2?B.s[i]:s1;o.e[i]=a2?B.e[i]:e1;o.k[i]=a2?B.k[i]:k;}}
static inline D tri(D m,D a,D b){if(a<b)swap(a,b);if(m>=a+b)return m;if(m<=-a-b)return 0.;auto c3=[](D x){return x>0?x*x*x:0.;};auto c2=[](D x){return x>0?x*x:0.;};if(b<1e-4*a)return a>1e-14?(c2(m+a)-c2(m-a))/(4*a):max(m,0.);return (c3(m+a+b)-c3(m+a-b)-c3(m-a+b)+c3(m-a-b))/(24*a*b);}
static inline D Phi(D t,D a,D b){if(a<b)swap(a,b);auto c2=[](D x){return x>0?x*x:0.;};if(a<1e-12)return t>0?1.:0.;if(b<1e-4*a)return min(1.,max(0.,(t+a)/(2*a)));return (c2(t+a+b)-c2(t+a-b)-c2(t-a+b)+c2(t-a-b))/(8*a*b);}
// raw strings of one level of tiles
struct Raw{int n,P;vector<D> dg,ra,rp,re,hL,hU;void init(int n_,int P_){n=n_;P=P_;dg.assign((size_t)(P+1)*n,0.);ra.assign((size_t)P*n,0.);rp.assign((size_t)P*n,0.);re.assign(n,0.);hL.assign(n,0.);hU.assign(n,0.);}};
struct Ctx{ // one cell, bin and band
  D a,b,uk,ru,ds,c;int n,l,P,DM;D p_,q_;D rn[MP];long cnt=0;int lev;Raw*o;D x,y;const Disk*d1,*d2;
  D wd(D u)const{if(u>=q_)return 1;if(u<=p_)return 0;D t=tan(u);return min(1.,max(0.,t*t/ds-l));}
  D J(D x,D y)const{if(x>=q_)return y-x;if(y<=p_)return 0;auto F=[&](D u){return (tan(u)-u)/ds-l*u;};D s=0,lo=max(x,p_),hi=min(y,q_);if(hi>lo)s+=F(hi)-F(lo);lo=max(x,q_);if(y>lo)s+=y-lo;return s;}
  void pts(Pts&p,D cu0,D cs0,D hu,D hs,int from,int to)const{static const D X[17]={-1,-1,-1,0,0,0,1,1,1,-.5,.5,0,0,-.5,.5,-.5,.5},Y[17]={-1,0,1,-1,0,1,-1,0,1,0,0,-.5,.5,-.5,-.5,.5,.5};
    if(from==0){D C[3],S[3],w[3];for(int i=0;i<3;i++){D u=uk+(cu0+hu*(i-1))*ru;C[i]=cos(u);S[i]=sin(u);w[i]=lev?min(1.,max(0.,(1/(C[i]*C[i])-1)/ds-l)):0;}for(int i=0;i<9;i++){p.cu[i]=C[i/3];p.su[i]=S[i/3];p.q[i]=lev?sqrt(1+ds*(l+w[i/3]*(.5+.5*(cs0+hs*Y[i])))):1;}from=9;}
    for(int i=from;i<to;i++){D u=uk+(cu0+hu*X[i])*ru;p.cu[i]=cos(u);p.su[i]=sin(u);p.q[i]=lev?sqrt(1+ds*(l+min(1.,max(0.,(1/(p.cu[i]*p.cu[i])-1)/ds-l))*(.5+.5*(cs0+hs*Y[i])))):1;}}
  inline int mod(long i)const{return (int)(i&(n-1));}
  void unit(D w,int sgn,D cu0,D cs0,D hu,D hs,int dep_);
};
void Ctx::unit(D w,int sgn,D cu0,D cs0,D hu,D hs,int dep_){
  cnt++;Raw&O=*o;D*dg=O.dg.data(),*RE=O.re.data(),*HL=O.hL.data(),*HU=O.hU.data();Pts pt;Geo G1,G2;Row g[MP],A_,B_;bool ln=d2!=nullptr;
  auto ev=[&](int p,int,int){const int from=0,to=16;if(ln){row(G1,rn[p],A_,from,to);row(G2,rn[p],B_,from,to);lensrow(A_,B_,g[p],from,to);}else row(G1,rn[p],g[p],from,to);};
  pts(pt,cu0,cs0,hu,hs,0,9);for(int i=9;i<NPT;i++)pt.q[i]=pt.q[4],pt.cu[i]=pt.cu[4],pt.su[i]=pt.su[4];geo(pt,*d1,G1,16);if(ln)geo(pt,*d2,G2,16);for(int p=0;p<3;p++)ev(p*P,0,9);
  int cn=0,wh=0;for(int p=0;p<3;p++)for(int i=0;i<9;i++){cn+=g[p*P].k[i]==1;wh+=g[p*P].k[i]==2;}
  if(!cn&&!(wh&&wh<27)){if(wh){for(size_t i=0;i<(size_t)(P+1)*n;i++)dg[i]+=sgn*w;for(int i=0;i<n;i++)HL[i]+=sgn*w,HU[i]+=sgn*w;}return;}
  D ux=uk+(cu0-hu)*ru,uy=uk+(cu0+hu)*ru,wa=wd(ux),wb=wd(uy),wm=wd(uk+cu0*ru),wj=J(ux,uy)/(2*hu*ru),kp=(wb-wa)/2/wj,et=SF*max(fabs((wa+wb)/2/wj-1),fabs(wm/wj-1)),bk=0;if(wa==0&&wb>0)et=max(et,1.);bool sing=cn<27;D ref=0;
  for(int p=2;p>=0&&ref==0;p--)for(int i=8;i>=0;i--)if(g[p*P].k[i]==1){ref=(g[p*P].s[i]+g[p*P].e[i])/2;break;}
  struct M{D b,x,y,v,xx,yy,zz,xy,xz,yz,del,kd;}m[2];D bad=0,bx=0,by=0;
  auto split=[&](bool early){if(dep_<DM&&(early||sing||w*(bad+(bx+by+bk)/3)>TOL)){bool su=!lev||sing||max(bx,bk)>by/2,ss=lev&&(sing||by>max(bx,bk)/2);int a_=su?2:1,b_=ss?2:1;D jt=su?J(ux,uy):1;
      for(int i=0;i<a_;i++)for(int j=0;j<b_;j++){D ww=su?w*(jt>0?J(uk+(cu0+hu*(i-1))*ru,uk+(cu0+hu*i)*ru)/jt:0)/b_:w/b_;if(ww>0)unit(ww,sgn,su?cu0+hu*(i-.5):cu0,ss?cs0+hs*(j-.5):cs0,su?hu/2:hu,ss?hs/2:hs,dep_+1);}return true;}return false;};
  if(sing&&split(true))return;
  if(!sing){pts(pt,cu0,cs0,hu,hs,9,17);{geo(pt,*d1,G1,24);if(ln)geo(pt,*d2,G2,24);}int h=P>1?P/2:0;Row X0,Xm,Xp;
    auto evx=[&](int p,int,int,Row&o_){const int from=0,to=24;if(ln){row(G1,rn[p],A_,from,to);row(G2,rn[p],B_,from,to);lensrow(A_,B_,o_,from,to);}else row(G1,rn[p],o_,from,to);};
    evx(P,8,17,X0);evx(P-h,4,17,Xm);evx(P+h,4,17,Xp);
    for(int p=0;p<3;p++){Row&z=g[p*P];for(int i=0;i<9;i++){D t=TP*rint(((z.s[i]+z.e[i])/2-ref)*TI);z.s[i]-=t;z.e[i]-=t;}}
    for(int E=0;E<2;E++){D ic=1/c;auto V=[&](int p,int i,int j){const Row&z=g[(p+1)*P];return (E?z.e:z.s)[(i+1)*3+j+1]*ic;};M&q=m[E];q.b=V(0,0,0);q.x=(V(0,1,0)-V(0,-1,0))/2;q.y=(V(0,0,1)-V(0,0,-1))/2;q.v=(V(1,0,0)-V(-1,0,0))/2;q.xx=(V(0,1,0)+V(0,-1,0))/2-q.b;q.yy=(V(0,0,1)+V(0,0,-1))/2-q.b;q.zz=(V(1,0,0)+V(-1,0,0))/2-q.b;
      q.xy=(V(0,1,1)-V(0,1,-1)-V(0,-1,1)+V(0,-1,-1))/4;q.xz=(V(1,1,0)-V(1,-1,0)-V(-1,1,0)+V(-1,-1,0))/4;q.yz=(V(1,0,1)-V(1,0,-1)-V(-1,0,1)+V(-1,0,-1))/4;q.del=0;
      auto mdl=[&](D x,D y,D z){return q.b+q.x*x+q.y*y+q.v*z+q.xx*x*x+q.yy*y*y+q.zz*z*z+q.xy*x*y+q.xz*x*z+q.yz*y*z;};
      for(int p=-1;p<2;p++)for(int i=-1;i<2;i++)for(int j=-1;j<2;j++)q.del=max(q.del,fabs(V(p,i,j)-mdl(i,j,p)));
      D hz=P>1?D(h)/P:0;auto pr=[&](const Row&z,int i,D x,D y,D zz){if(z.k[i]!=1){q.del=max(q.del,1e3);return;}D t=TP*rint(((z.s[i]+z.e[i])/2-ref)*TI),v=((E?z.e:z.s)[i]-t)*ic;q.del=max(q.del,fabs(v-mdl(x,y,zz)));};
      pr(X0,9,-.5,0,0);pr(X0,10,.5,0,0);pr(X0,11,0,-.5,0);pr(X0,12,0,.5,0);pr(Xm,4,0,0,-hz);pr(Xp,4,0,0,hz);for(int i=13;i<17;i++){D x=(i-13)&1?.5:-.5,y=(i-13)&2?.5:-.5;pr(Xm,i,x,y,-hz);pr(Xp,i,x,y,hz);}
      q.del*=SF;D pm=fabs(q.x)+fabs(q.xz),qm=fabs(q.y)+fabs(q.yz);q.kd=fabs(kp)*pm/3+et*(pm+qm);q.del+=et*(pm+fabs(q.xx));bk=max(bk,3*et*fabs(q.x)+q.kd);bad=max(bad,q.del);bx=max(bx,fabs(q.xx));by=max(by,fabs(q.yy));}
    if(dep_>=DM&&w*bad>50*TOL)sing=true;if(split(false))return;}
  if(sing){for(int p=0;p<=2*P;p++)ev(p,0,9);static thread_local vector<D> tv;auto un=[&](Row&z){
      #pragma omp simd
      for(int i=0;i<9;i++){D t=TP*rint(((z.s[i]+z.e[i])/2-ref)*TI);z.s[i]-=t;z.e[i]-=t;}};
    // window of tiles that the node values or the errors can touch
    for(int p=0;p<=2*P;p++)un(g[p]);D lo0=1e300,hi0=-1e300;bool full=false;for(int p=0;p<=2*P;p++){if(g[p].k[4]==2)full=true;for(int i=0;i<9;i++){if(g[p].k[i]==1){lo0=min(lo0,g[p].s[i]);hi0=max(hi0,g[p].e[i]);}}lo0=min(lo0,min(g[p].s[4],g[p].e[4]));hi0=max(hi0,max(g[p].s[4],g[p].e[4]));}
    long w0=(long)floor(lo0/c)-1,w1=(long)floor(hi0/c)+1;if(full||w1-w0+1>=n){w0=0;w1=n-1;}int W=w1-w0+1;tv.assign((size_t)(P+4)*W,0.);D*t0=&tv[(size_t)(P+1)*W],*t1=t0+W,*te=t1+W;for(int i=0;i<W;i++)t0[i]=1e9,t1[i]=-1e9;bool wrap=W==n;auto ix=[&](long i)->int{return wrap?(int)((i-w0)&(n-1)):(int)(i-w0);};
    for(int p=0;p<=P;p++){D*v=&tv[(size_t)p*W];const Row&z=g[2*p];if(z.k[4]==1){D s=z.s[4]/c,e=z.e[4]/c,ww=sgn*w;long i=(long)floor(s),j=(long)floor(e);if(i==j)v[ix(i)]+=ww*(e-s);else{v[ix(i)]+=ww*(i+1-s);v[ix(j)]+=ww*(e-j);for(long t=i+1;t<j;t++)v[ix(t)]+=ww;}}else if(z.k[4]==2)for(int i=0;i<W;i++)v[i]=sgn*w;D*G=dg+(size_t)p*n;for(int i=0;i<W;i++){G[mod(w0+i)]+=v[i];t0[i]=min(t0[i],v[i]);t1[i]=max(t1[i],v[i]);}}
    for(int p=0;p<P;p++){const Row&A0=g[2*p],&A1=g[2*p+2];D es=0,ee=0,el=0,lo=1e9,hi=-1e9;for(int o_=0;o_<3;o_++){const Row&z=g[2*p+o_];D cs=((2-o_)*A0.s[4]+o_*A1.s[4])/2,ce=((2-o_)*A0.e[4]+o_*A1.e[4])/2;for(int i=0;i<9;i++){D x=z.s[i]-cs,y=z.e[i]-ce;es=max(es,fabs(x));ee=max(ee,fabs(y));el=max(el,fabs(x-y));if(z.k[i]==1)lo=min(lo,z.s[i]),hi=max(hi,z.e[i]);}}
      if(hi<lo)continue;D gp=max(fabs(A1.s[4]-A0.s[4]),fabs(A1.e[4]-A0.e[4]))/c/4,er=SF*w*max(max(es,ee),el)/c+w*gp,tl=SF*w*el/c;long i0=(long)floor(lo/c),last=(long)floor(hi/c);if(last-i0>=n)last=i0+n-1;D*R=O.ra.data()+(size_t)p*n;for(long i=i0;i<=last;i++){R[mod(i)]+=er;D&x=te[ix(i)];x=max(x,min(w,2*er));}O.rp[(size_t)p*n+mod(last)]+=tl;}
    for(int i=0;i<W;i++){D l=t0[i]-te[i],u=t1[i]+te[i];int k=mod(w0+i);HL[k]+=sgn>0?max(l,0.):max(l,-w);HU[k]+=sgn>0?min(u,w):min(u,0.);}return;}
  long I0[2],I1[2];D T_[17*70],F_[17*70];static thread_local vector<D> Tb,Fb;
  for(int E=0;E<2;E++){M&q=m[E];D sg=E?sgn*w:-sgn*w;D z0[MP],ax[MP],ay[MP];for(int p=0;p<=P;p++){D e=2.*p/P-1;z0[p]=q.b+e*q.v+e*e*q.zz+(q.xx+q.yy)/3+kp*(q.x+e*q.xz)/3;ax[p]=fabs(q.x+e*q.xz);ay[p]=fabs(q.y+e*q.yz);}
    D dq_=2*(fabs(q.xx)+fabs(q.yy))/3+fabs(q.xy)+q.kd,lo=1e300,hi=-1e300;for(int p=0;p<=P;p++){lo=min(lo,z0[p]-ax[p]-ay[p]);hi=max(hi,z0[p]+ax[p]+ay[p]);}D zc=fabs(q.zz)/(P*P),pad=dq_+q.del+zc;lo-=pad;hi+=pad;
    long i0=(long)floor(lo),i1=(long)floor(hi);I0[E]=i0;I1[E]=i1;D cr=fabs(q.xz)+fabs(q.yz),va=fabs(q.v+kp*q.xz/3),V=(va+cr)/P;bool mono=va>cr;int W_=i1-i0+2;D*Tn=T_,*Fn=F_;if(W_>70){Tb.resize((size_t)(P+1)*W_);Fb.resize((size_t)(P+1)*W_);Tn=Tb.data();Fn=Fb.data();}
    for(int p=0;p<=P;p++)for(int k=0;k<W_;k++){Tn[p*W_+k]=tri(z0[p]-i0-k,ax[p],ay[p]);Fn[p*W_+k]=Phi(z0[p]-i0-k,ax[p],ay[p]);}
    for(int k=0;k+1<W_;k++){D l=1e9,u=-1e9;int i=mod(i0+k);for(int p=0;p<=P;p++){D v=Tn[p*W_+k]-Tn[p*W_+k+1];dg[(size_t)p*n+i]+=sg*v;l=min(l,v);u=max(u,v);}D x=pad+(mono?0:V);l=max(0.,l-x);u=min(1.,u+x);HL[i]+=sg>0?sg*l:sg*u;HU[i]+=sg>0?sg*u:sg*l;}
    for(int p=0;p<P;p++)for(int k=1;k+1<W_;k++){D s_=fabs(Tn[(p+1)*W_+k]-Tn[p*W_+k]),fa=min(Fn[p*W_+k],Fn[(p+1)*W_+k]),fb=max(Fn[p*W_+k],Fn[(p+1)*W_+k]),gap=V/2;
      if(mono){D X=max(0.,s_-max(2*(va-cr)*fa,2*va-2*(va+cr)*(1-fa))/P),Y=max(0.,min(2*(va+cr)*fb,2*va-2*(va-cr)*(1-fb))/P-s_);gap=min(V/2,X+Y>0?X*Y/(X+Y):0.);}O.ra[(size_t)p*n+mod(i0+k-1)]+=w*(gap+dq_+q.del+zc);}
    RE[mod(i1)]+=w*(q.del+zc);}
  {long s=I0[0],e=I0[1];D v=e>s?sgn*w:-sgn*w;for(long i=min(s,e);i<max(s,e);i++){int k=mod(i);for(int p=0;p<=P;p++)dg[(size_t)p*n+k]+=v;HL[k]+=v;HU[k]+=v;}}
}
// finished string: digits, errors, range
struct Str{vector<float> m0,m1,dl,rs,up,gr,lo;};
static void finish(Raw&R,Str&S,bool err){int n=R.n,P=R.P;for(auto*v:{&S.m0,&S.m1,&S.dl,&S.rs,&S.up,&S.gr,&S.lo})v->assign(n,0.f);static thread_local vector<D> ad,de,rr;ad.assign(n,0.);de.assign(n,0.);rr=R.re;static thread_local vector<D> sh;sh.assign(n,0.);const D*dg=R.dg.data();
  for(int i=0;i<n;i++){D q=0,r=0;for(int p=0;p<P;p++){q=max(q,R.rp[(size_t)p*n+i]);r=max(r,R.ra[(size_t)p*n+i]);}rr[i]+=q;ad[i]=r;}for(int i=0;i<n;i++)de[i]=ad[(i+n-1)%n]+ad[i];
  auto g=[&](int p,int i){return dg[(size_t)p*n+i];};
  if(err){auto e=[&](int p,int i){D t=(D)p/P;return g(p,i)-(1-t)*g(0,i)-t*g(P,i);};static thread_local vector<char> z;z.assign(n,0);for(int i=0;i<n;i++){bool t=ad[i]<1e-9&&rr[i]<1e-9;for(int p=0;p<=P&&t;p++)t=fabs(e(p,i))<1e-9;z[i]=t;}
    int st=0;while(st<n&&!z[st])st++;D E[MP]={0};for(int j=0;j<n;j++){int i=(st+j)%n;D M=0;D m0_=0,m1_=0;for(int p=0;p<=P;p++){E[p]+=e(p,i);M=max(M,fabs(E[p]));m0_=min(m0_,E[p]);m1_=max(m1_,E[p]);}int nx=(i+1)%n;bool end=(z[i]&&z[nx])||j==n-1;if(end){S.rs[i]+=M;for(D&x:E)x=0;S.dl[i]=ad[i];}else if(CEN){sh[i]=(m0_+m1_)/2;S.dl[i]=(m1_-m0_)/2+ad[i];}else S.dl[i]=M+ad[i];S.rs[i]+=rr[i];}}
  for(int i=0;i<n;i++){D lo=1,hi=0,gg=0;int im=(i+n-1)%n,ip=(i+1)%n;D d=de[i]+rr[i];for(int p=0;p<=P;p++){D v=g(p,i);lo=min(lo,v);hi=max(hi,v);gg=max(gg,fabs(g(p,ip)-v));}
    lo=min(1.,max(0.,max(R.hL[i],lo-d)));hi=max(0.,min(1.,min(R.hU[i],hi+d)));if(lo<1e-7)lo=0;if(hi<1e-7)hi=0;if(hi>1-1e-7)hi=1;if(lo>1-1e-7)lo=1;S.m0[i]=g(0,i)+sh[i]-sh[im];S.m1[i]=g(P,i)+sh[i]-sh[im];S.lo[i]=lo;S.up[i]=hi;D x=min(1.,gg+ad[im]+2*ad[i]+ad[ip]+rr[i]+rr[ip]);S.gr[i]=x<1e-7?0:x;}}
static inline float cww(float lo,float up){float a=lo>.5f?lo:min(up,.5f);return sqrtf(max(0.f,a*(1-a)));}
static inline float cw3(float lo,float up){if(up<1e-9f||lo>1-1e-9f)return 0;float t=lo>.75f?lo:min(up,.75f);if(t<=0)return 0;t=min(1.f,max(1e-9f,t));float v=min(1.f,max(1e-9f,1-t));return powf(t,.75f)*powf(v,.25f);}
// strings needed: D in the bands of the first three twelfths (near pairs), N everywhere; bands without area in the bin are skipped
static vector<array<int,2>> slist(int b,int nu,int ns,bool far){vector<array<int,2>> o;int nb=12*ns;D ds=1./36/ns,u1=M_PI/6*(b+1)/nu;for(int l=0;l<nb;l++)if(tan(u1)*tan(u1)/ds-l>1e-9){if(!far&&l<DND*ns)o.push_back({0,l});o.push_back({1,l});}return o;}
extern "C" int nslist(int b,int nu,int ns,int far,int*o){auto v=slist(b,nu,ns,far);if(o)for(size_t i=0;i<v.size();i++)o[2*i]=v[i][0],o[2*i+1]=v[i][1];return v.size();}
// Fields (strs2): 0 m0, 1 m1 centered digits; 2 dl; 3 |step| of the digits used to the next tile (+ second difference of 12); 4 the same for the true digits; 5 rs; 6 up; 7 w; 8 w3; 9 eh; 10 w of the turned partner; 11 w3 of the turned partner; 12 ec:
// e(delta) = integral over [0, delta] of the tile - delta * digit lies in ec +- eh for all delta in [0, 1] and all distances of the cell
static void quant(const Str&S,const float*wy,const float*wy3,const float*el,const float*eu,int n,D Q,int16_t*o){D s=0,pr=0;auto up=[&](D z){return (int16_t)(z>1e-7f?min(32000.,ceil(z*Q-1e-4)):0);};
  for(int k=0;k<2;k++){s=pr=0;const float*m=k?S.m1.data():S.m0.data();for(int i=0;i<n;i++){s+=m[i];D r=nearbyint(s*Q);o[k*n+i]=(int16_t)(r-pr);pr=r;}}
  for(int i=0;i<n;i++)o[12*n+i]=(int16_t)nearbyint((el[i]+eu[i])/2*Q);
  for(int i=0;i<n;i++){int ip=(i+1)%n,i2=(i+2)%n,g=max(abs(o[ip]-o[i]),abs(o[n+ip]-o[n+i]));o[2*n+i]=up((D)(float)(S.dl[i]+.5/Q));o[3*n+i]=g+abs(o[12*n+i2]-2*o[12*n+ip]+o[12*n+i]);o[5*n+i]=up(S.rs[i]);o[6*n+i]=up(S.up[i]);float w=cww(S.lo[i],S.up[i]);o[7*n+i]=up(w);o[8*n+i]=up(cw3(S.lo[i],S.up[i]));
    D c=o[12*n+i]/Q;o[9*n+i]=up(max(eu[i]-c,c-el[i]));o[10*n+i]=up(wy[i]);o[11*n+i]=up(wy3[i]);}
  // step of the true digits: from the nodes, or from the digits used and the error of the partial sums
  for(int i=0;i<n;i++){int im=(i+n-1)%n,ip=(i+1)%n;int a=up(S.gr[i]),b=max(abs(o[ip]-o[i]),abs(o[n+ip]-o[n+i]))+o[2*n+im]+2*o[2*n+i]+o[2*n+ip]+o[5*n+i]+o[5*n+ip];o[4*n+i]=min(a,b);}}
extern "C" long cellstr(D a,D b,int bin,int nu,int na,int ns,int far,int P,int DM,int Qb,int16_t*out,D*wt){
  auto sl=slist(bin,nu,ns,far);D ds=1./36/ns,u0=M_PI/6*bin/nu,u1=M_PI/6*(bin+1)/nu;int LR=(int)ceil((b+2.4)/S3)+1;vector<Disk> dk;for(int j=-LR;j<=LR;j++)for(int i=-2*LR;i<=2*LR;i++){D x=2*i+(j&1),y=j*S3,q=hypot(x,y);if(q>a-2.4&&q<b+2.4)dk.push_back({x,y});}
  vector<array<int,2>> pr;for(size_t i=0;i<dk.size();i++)for(size_t j=i+1;j<dk.size();j++)if(hypot(dk[i].x-dk[j].x,dk[i].y-dk[j].y)<2.1)pr.push_back({(int)i,(int)j});
  Ctx C;C.a=a;C.b=b;C.uk=(u0+u1)/2;C.ru=(u1-u0)/2;C.ds=ds;C.P=P;C.DM=DM;for(int p=0;p<=2*P;p++)C.rn[p]=a+(b-a)*p/(2*P);long cnt=0;static thread_local Raw N,M;static thread_local Str S,Z,ZN;static thread_local vector<D> an,rn;static thread_local vector<float> wy,wy3,d4,el,eu,wz;
  int ns_=ns,nl=0;for(auto&s:sl)nl=max(nl,s[1]+1);
  // finished strings of one tile size for one band: N, and D = M - N if wanted
  auto make=[&](int l,int n,bool D_,bool err,Str&o){C.l=l;C.n=n;C.c=TP/n;C.p_=atan(sqrt(l*ds));C.q_=atan(sqrt((l+1)*ds));N.init(n,P);auto one=[&](Raw&R,int lev){C.o=&R;C.lev=lev;for(D&x:R.dg)x+=1;for(D&x:R.hL)x+=1;for(D&x:R.hU)x+=1;C.d2=nullptr;for(auto&d:dk){C.d1=&d;C.unit(1,-1,0,0,1,lev,0);}if(lev)for(auto&q:pr){C.d1=&dk[q[0]];C.d2=&dk[q[1]];C.unit(1,1,0,0,1,1,0);}};
    one(N,1);if(D_){M.init(n,P);one(M,0);auto comb=[&](vector<D>&x,const vector<D>&y,D s){for(size_t i=0;i<x.size();i++)x[i]+=s*y[i];};D te=TE[l/ns_],tc=1-te;for(int i=0;i<n;i++){D x=M.hL[i]-tc*N.hU[i],y=M.hU[i]-tc*N.hL[i];if(te>0){x=max(x,te*M.hL[i]);y=min(y,M.hU[i]);}M.hL[i]=x;M.hU[i]=y;}comb(M.dg,N.dg,-tc);comb(M.ra,N.ra,tc);comb(M.rp,N.rp,tc);comb(M.re,N.re,tc);finish(M,o,err);}else finish(N,o,err);cnt+=C.cnt;C.cnt=0;};
  for(size_t k=0;k<sl.size();k++){auto[t,l]=sl[k];make(l,na,t==0,true,S);wt[k]=C.J(u0,u1)/(u1-u0);make(l,4*na,t==0,false,Z);int n4=4*na;wy.assign(na,0.f);wy3.assign(na,0.f);d4.resize(n4);for(int i=0;i<n4;i++){float x=cww(Z.lo[i],Z.up[i]);d4[i]=x*x;}
    for(int i=0;i<na;i++)wy[i]=cww(S.lo[i],S.up[i]);wz.assign(na,0.f);
    Raw&R4=t==0?M:N;static thread_local vector<D> a4,r4;a4.assign(n4,0.);r4=R4.re;for(int i=0;i<n4;i++){D q=0,r=0;for(int p=0;p<P;p++){q=max(q,R4.rp[(size_t)p*n4+i]);r=max(r,R4.ra[(size_t)p*n4+i]);}r4[i]+=q;a4[i]=r;}
    // digit of the tile shifted by s quarters: least and greatest over the cell, from the nodes and the error between them
    static thread_local vector<float> ql,qh;ql.assign(n4,0.f);qh.assign(n4,0.f);for(int s=0;s<n4;s++){D lo=1e9,hi=-1e9,rq=0;for(int c=0;c<4;c++)rq+=r4[(s+c)%n4];for(int p=0;p<=P;p++){const D*g=R4.dg.data()+(size_t)p*n4;D x=0;for(int c=0;c<4;c++)x+=g[(s+c)%n4];lo=min(lo,x);hi=max(hi,x);}
      D v=a4[(s+n4-1)%n4]+a4[(s+3)%n4]+rq;lo-=v;hi+=v;D l2=0,h2=0;for(int c=0;c<4;c++)l2+=Z.lo[(s+c)%n4],h2+=Z.up[(s+c)%n4];ql[s]=max(lo,l2)/4;qh[s]=min(hi,h2)/4;}
    for(int j=0;j<4;j++)for(int i=0;i<na;i++){int s=4*i+j;float A=min(ql[s],ql[(s+1)%n4]),B=max(qh[s],qh[(s+1)%n4]),dd=(d4[s%n4]+d4[(s+4)%n4])/4;float lo=max(0.f,A-dd),hi=min(1.f,B+dd);if(B<1e-7f)hi=0;if(A>1-1e-7f)lo=1;if(j==0)wy[i]=cww(S.lo[i],S.up[i]);wy[i]=max(wy[i],cww(lo,hi));wy3[i]=max(wy3[i],cw3(lo,hi));}
    if(t==0){finish(N,ZN,false);an.assign(n4,0.);rn=N.re;for(int i=0;i<n4;i++){D q=0,r=0;for(int p=0;p<P;p++){q=max(q,N.rp[(size_t)p*n4+i]);r=max(r,N.ra[(size_t)p*n4+i]);}rn[i]+=q;an[i]=r;}D tv=TV[l/ns],gn=max(tv*tv,2*tv-tv*tv);
      // variance of D + t N on the tile shifted by s quarters, over the cell: node values, errors between the nodes and between the shifts
      static thread_local vector<D> vq,dn4,Es;Es.assign((size_t)n4*(P+1),0.); /* means of E: the variance is concave between two nodes or shifts, by at most (step of the mean)^2 / 4 */ vq.assign(n4,0.);dn4.assign(n4,0.);for(int i=0;i<n4;i++){D x=cww(ZN.lo[i],ZN.up[i]);dn4[i]=x*x;}
      for(int s=0;s<n4;s++){D v=0,ed=a4[(s+n4-1)%n4]+a4[(s+3)%n4],en=an[(s+n4-1)%n4]+an[(s+3)%n4];for(int c=0;c<4;c++)ed+=r4[(s+c)%n4],en+=rn[(s+c)%n4];for(int p=0;p<=P;p++){const D*g=M.dg.data()+(size_t)p*n4,*h=N.dg.data()+(size_t)p*n4;D x=0,y=0;for(int c=0;c<4;c++)x+=g[(s+c)%n4],y+=h[(s+c)%n4];x=max(0.,min(1.,x/4));y=max(0.,min(1.,y/4));D e=x+tv*y;Es[(size_t)s*(P+1)+p]=e;v=max(v,x+tv*tv*y-e*e);}D cp=0;for(int p=0;p<P;p++){D z=Es[(size_t)s*(P+1)+p+1]-Es[(size_t)s*(P+1)+p];cp=max(cp,z*z/4);}vq[s]=v+cp+(ed+gn*en)/4;}
      for(int i=0;i<na;i++){auto f=[&](D v){return v<1e-7?0.f:(float)sqrt(min(.25,v));};wz[i]=f(vq[4*i]);D v=0;for(int j=0;j<4;j++){int s=4*i+j;D cs=0;for(int p=0;p<=P;p++){D z=Es[(size_t)((s+1)%n4)*(P+1)+p]-Es[(size_t)s*(P+1)+p];cs=max(cs,z*z/4);}v=max(v,max(vq[s],vq[(s+1)%n4])+cs+(d4[s]+d4[(s+4)%n4]+gn*(dn4[s]+dn4[(s+4)%n4]))/4);}wy3[i]=f(v);}}
    {el.assign(na,0.f);eu.assign(na,0.f);for(int i=0;i<na;i++){D lo[5],hi[5];for(int s=0;s<5;s++)lo[s]=1e9,hi[s]=-1e9;D rq=0;for(int c=0;c<4;c++)rq+=r4[4*i+c];
        for(int p=0;p<=P;p++){const D*g=R4.dg.data()+(size_t)p*n4+4*i;D m=(g[0]+g[1]+g[2]+g[3])/4,x=0;for(int s=0;s<5;s++){D e=x/4-s/4.*m;lo[s]=min(lo[s],e);hi[s]=max(hi[s],e);if(s<4)x+=g[s];}}
        for(int s=1;s<4;s++){D v=((1-s/4.)*a4[(4*i+n4-1)%n4]+a4[4*i+s-1]+s/4.*a4[4*i+3]+rq)/4;lo[s]-=v;hi[s]+=v;}
        D L=0,H=0;for(int s=0;s<4;s++){D v=(d4[4*i+s])/4;L=min(L,min(lo[s],lo[s+1])-v);H=max(H,max(hi[s],hi[s+1])+v);}D b=wy[i]*wy[i];el[i]=max(L,-b);eu[i]=min(H,b);}}
    quant(S,wy.data(),wy3.data(),el.data(),eu.data(),na,ldexp(1.,Qb),out+k*NF*na);if(t==0)for(int i=0;i<na;i++)out[(k*NF+8)*na+i]=(int16_t)min(32000.,ceil(wz[i]*ldexp(1.,Qb)-1e-4));}
  return cnt;}
int main(int c,char**v){if(c<8){fprintf(stderr,"strs CELLS OUT na nu ns far threads [P DM Q SECS]\n");return 1;}int na=atoi(v[3]),nu=atoi(v[4]),ns=atoi(v[5]),far=atoi(v[6]),th=atoi(v[7]),P=c>8?atoi(v[8]):4,DM=c>9?atoi(v[9]):6,Q=c>10?atoi(v[10]):8;D secs=c>11?atof(v[11]):1e18;
  if(getenv("TOL"))TOL=atof(getenv("TOL"));if(getenv("CEN"))CEN=atoi(getenv("CEN"));if(getenv("TV"))sscanf(getenv("TV"),"%lf,%lf,%lf",TV,TV+1,TV+2);if(getenv("TE"))sscanf(getenv("TE"),"%lf,%lf,%lf",TE,TE+1,TE+2);vector<array<D,2>> cl;FILE*f=fopen(v[1],"r");D a,b;while(fscanf(f,"%lf %lf",&a,&b)==2)cl.push_back({a,b});fclose(f);vector<int> of(nu+1,0);for(int i=0;i<nu;i++)of[i+1]=of[i]+slist(i,nu,ns,far).size();size_t rec=(size_t)of[nu]*NF*na*2;
  string on=v[2],dn=on+".done";int fd=open(on.c_str(),O_RDWR|O_CREAT,0644),gd=open(dn.c_str(),O_RDWR|O_CREAT,0644);if(ftruncate(fd,rec*cl.size())||ftruncate(gd,cl.size())){perror("truncate");return 1;}vector<char> done(cl.size());if(pread(gd,done.data(),cl.size(),0)<0)return 1;
  vector<int> todo;for(size_t i=0;i<cl.size();i++)if(!done[i])todo.push_back(i);sort(todo.begin(),todo.end(),[&](int x,int y){return cl[x][1]>cl[y][1];});printf("%zu cells, %zu to do, %d strings, %.1f MB per cell\n",cl.size(),todo.size(),of[nu],rec/1e6);fflush(stdout);D t0=omp_get_wtime();size_t nd=0;D busy=0;
  #pragma omp parallel num_threads(th)
  {vector<int16_t> buf(rec/2);vector<D> wt(1000);
   #pragma omp for schedule(dynamic,1)
   for(size_t z=0;z<todo.size();z++){if(omp_get_wtime()-t0>secs)continue;int i=todo[z];D t=omp_get_wtime();for(int b=0;b<nu;b++)cellstr(cl[i][0],cl[i][1],b,nu,na,ns,far,P,DM,Q,buf.data()+(size_t)of[b]*NF*na,wt.data());if(pwrite(fd,buf.data(),rec,(off_t)(rec*i))!=(ssize_t)rec){perror("write");exit(1);}char o=1;if(pwrite(gd,&o,1,i)!=1)exit(1);
     #pragma omp critical
     {nd++;busy+=omp_get_wtime()-t;if(nd%200==0||nd==todo.size()){printf("%zu of %zu cells, %.0f s, %.2f CPU s per cell\n",nd,todo.size(),omp_get_wtime()-t0,busy/nd);fflush(stdout);}}}}
  printf("end: %zu cells in %.0f s, %.2f CPU h\n",nd,omp_get_wtime()-t0,busy/3600);return nd==todo.size()?0:2;}
