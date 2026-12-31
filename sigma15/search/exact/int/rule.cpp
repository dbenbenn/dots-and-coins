#include <cstdio>
#include <cstdlib>
// units.cpp: as ends.cpp, but with ONE rule for every arc end (quadratic model + remainder; chord error by convexity in the distance). Strings of one distance cell [a,b] for one direction bin [u0,u1], from arc ends, with explicit error terms (see exact/README.md).
// {f = 1} on the circle |x| = r is the complement of the disks of radius sqrt(sig) about l + sqrt(sig) u; indicator = 1 - sum of disks + sum of lenses (no triple overlaps for sig < 4/3).
// Tiles: rotation cell x region Dl = {(u, sig): sig in band l, sig <= sec^2 u}. Quadrature: Ku x Ks midpoints (sig = lower end + v * width(u)); distances: P subintervals of the cell.
// Error terms: qa = quadrature (kink: spread/4 where the end crosses a grid angle; curvature), ra = between distance nodes (kink |d beta|/4; curvature), re = error of the mean end (curvature only).
#include <cmath>
#include <vector>
#include <algorithm>
#include <cstring>
#include <array>
using namespace std; typedef double D; static const D S3=1.7320508075688772,TP=2*M_PI;
struct Arc{D s,e;int k;}; // k: 0 none, 1 arc, 2 whole circle
static inline D wrap(D x){return x-TP*rint(x/TP);}
static inline Arc arc(D lx,D ly,D r,D sg,D cu,D su){D q=sqrt(sg),x=lx+q*cu,y=ly+q*su,R=sqrt(x*x+y*y),f=atan2(y,x);if(r>=R+q||R>=r+q)return{f,f,0};if(r+R<=q)return{f-M_PI,f+M_PI,2};D c=(r*r+R*R-sg)/(2*r*R);c=c>1?1:c<-1?-1:c;D p=acos(c);return{f-p,f+p,1};} // ends clamped: an empty arc sits at its tangency point
struct Lens{D s,e;int k;};
static inline Lens lens(const Arc&a,const Arc&b){if(a.k==2)return{b.s,b.e,b.k};if(b.k==2)return{a.s,a.e,a.k};D d=TP*rint((a.s+a.e-b.s-b.e)/(2*TP));D s=max(a.s,b.s+d),e=min(a.e,b.e+d);if(!a.k||!b.k||e<=s){D m=(s+e)/2;return{m,m,0};}return{s,e,1};}

// closed.cpp: the rule without splitting (exact/int/DESIGN): one box per region (two if the band changes from cut to full inside the bin), three kinds of units with closed forms and explicit errors:
// end (linear end, one uniform law), gap between two arcs that may be closed (vertex), tangent arc (h^2 linear, uniform law). TEST=1: every unit is compared with its converged tails at P+1 distances.
static int TEST=0;static D worst[8];static long nbad[8],ntot[8];static D QT=.05,ETM=.06,LOSS[8];
extern "C" void settol(double t){QT=t;} extern "C" void setet(double t){ETM=t;} extern "C" void settest(int t,D*w){TEST=t;if(w)for(int i=0;i<8;i++)w[i]=worst[i],w[8+i]=nbad[i],w[16+i]=ntot[i],w[24+i]=LOSS[i];for(int i=0;i<8;i++)worst[i]=0,nbad[i]=ntot[i]=0,LOSS[i]=0;}
struct Q{D b,x,y,z,xx,yy,zz,xy,xz,yz;D quad()const{return fabs(xx)+fabs(yy)+fabs(zz)+fabs(xy)+fabs(xz)+fabs(yz);}};
static Q operator-(const Q&a,const Q&b){return{a.b-b.b,a.x-b.x,a.y-b.y,a.z-b.z,a.xx-b.xx,a.yy-b.yy,a.zz-b.zz,a.xy-b.xy,a.xz-b.xz,a.yz-b.yz};}
template<class F>static Q fit(F f,D e){auto V=[&](int i,int j,int k){return f(e*i,e*j,e*k);};Q q;D z=V(0,0,0);q.b=z;q.x=(V(1,0,0)-V(-1,0,0))/2/e;q.y=(V(0,1,0)-V(0,-1,0))/2/e;q.z=(V(0,0,1)-V(0,0,-1))/2/e;q.xx=((V(1,0,0)+V(-1,0,0))/2-z)/e/e;q.yy=((V(0,1,0)+V(0,-1,0))/2-z)/e/e;q.zz=((V(0,0,1)+V(0,0,-1))/2-z)/e/e;
  q.xy=(V(1,1,0)-V(1,-1,0)-V(-1,1,0)+V(-1,-1,0))/4/e/e;q.xz=(V(1,0,1)-V(1,0,-1)-V(-1,0,1)+V(-1,0,-1))/4/e/e;q.yz=(V(0,1,1)-V(0,1,-1)-V(0,-1,1)+V(0,-1,-1))/4/e/e;return q;}
static D Lw(D u,D p){return u>=p?u:u<=-p?0.:(u+p)*(u+p)/(4*p);}
static D chord(D v,D p){v=fabs(v);return min(v/2,v*v/(4*max(p,1e-12)));} static D law(D p,D q){D a=max(p,q),b=min(p,q);return min(b/2,b*b/(12*max(a,1e-12)));}

// rule.cpp: units of four kinds: regular end; gap between two regular arcs (vertex); crude interval; split into KS pieces of the directions, only for the disks that need it.
static D PF=.5;extern "C" void setpf(double x){PF=x;} static int KS=4,DMX=1,TG=1;extern "C" void setkp(int){} extern "C" void setcr(int){} extern "C" void settg(int k){TG=k;}static D TH=0;static D CNT[8],BR[2][8];extern "C" void brk(D*o){for(int i=0;i<16;i++)o[i]=BR[i/8][i%8],BR[i/8][i%8]=0;}extern "C" void setks(int k,int d,D t){KS=k;DMX=d;TH=t;} extern "C" void cnt(D*o){for(int i=0;i<8;i++)o[i]=CNT[i],CNT[i]=0;}
struct Box{D c,h,w;int t;};struct Arc3{int k;Q s,e;D del,slo,shi,elo,ehi;};struct Pr{int a,b;long t;};struct Act{int d;int cs,ce;};
struct Ctx{int n,l,lev;D c,ds,rm,rh;vector<array<D,2>> dk;vector<long> base;vector<D> f0;vector<D> m0,m1,ad,rs;};
static void dep(Ctx&C,int kind,D cf,long i0,const vector<D>&t0,const vector<D>&t1,const vector<D>&ka,D k1){int G=t0.size(),n=C.n;auto mod=[&](long i){return (int)(((i%n)+n)%n);};D a=fabs(cf);for(int g=0;g<G;g++){C.m0[mod(i0+g)]+=cf*(t0[g]-(g+1<G?t0[g+1]:0));C.m1[mod(i0+g)]+=cf*(t1[g]-(g+1<G?t1[g+1]:0));if(g)C.ad[mod(i0+g-1)]+=a*ka[g],LOSS[kind]+=a*ka[g];}C.rs[mod(i0+G-1)]+=a*k1;LOSS[kind]+=a*k1;CNT[kind]++;}
static void run(Ctx&C,D cf,long i,long j){for(;i<j;i++){int k=((i%C.n)+C.n)%C.n;C.m0[k]+=cf;C.m1[k]+=cf;}}
struct Geo{const Ctx&C;Box B;D Wm,kp,et,mq=0;Geo(const Ctx&C_,Box b):C(C_),B(b){{auto Fw=[&](D u){return (tan(u)-u)/C.ds-C.l*u;};Wm=B.t?1:(Fw(b.c+b.h)-Fw(b.c-b.h))/(2*b.h);}kp=B.t?0:(wid(1)-wid(-1))/2/Wm;et=0;if(!B.t){/* density 1+kp x+mq(x^2-1/3)+rest, |rest|<=et */mq=((wid(1)+wid(-1))/2-wid(0))/Wm;for(int i=-4;i<5;i++){D x=i*.25;et=max(et,fabs(wid(x)/Wm-1-kp*x-mq*(x*x-1./3)));}}}
  D wid(D x)const{if(B.t)return 1;D t=tan(B.c+B.h*x);return max(0.,t*t/C.ds-C.l);}
  // both ends of the arc of disk d in tiles; k=0 no arc
  int ends(int d,D x,D y,D z,D&s,D&e)const{D u=B.c+B.h*x,q=C.lev?sqrt(1+C.ds*(C.l+wid(x)*(1+y)/2)):1.,X=C.dk[d][0]+q*cos(u),Y=C.dk[d][1]+q*sin(u),r=C.rm+C.rh*z,R=sqrt(X*X+Y*Y),f=atan2(Y,X),G=(r*r+R*R-q*q)/(2*r*R);f-=TP*rint((f-C.f0[d])/TP);if(G>=1){s=e=f/C.c;return 0;}D h=acos(max(G,-1.));s=(f-h)/C.c;e=(f+h)/C.c;return 1;}};
static void proc(Ctx&C,Box B,vector<Act> act,const vector<Pr>&prs,int dep_){Geo G(C,B);D w=B.w;vector<Arc3> ar(act.size());vector<int> ix(C.dk.size(),-1);
  for(size_t i=0;i<act.size();i++){int d=act[i].d;ix[d]=i;Arc3&v=ar[i];int n1=0,N=0;v.slo=v.elo=1e9;v.shi=v.ehi=-1e9;for(int a=-2;a<3;a++)for(int b=-2;b<3;b++)for(int c=-2;c<3;c++){D s,e;n1+=G.ends(d,a*.5,b*.5,c*.5,s,e);N++;v.slo=min(v.slo,s);v.shi=max(v.shi,s);v.elo=min(v.elo,e);v.ehi=max(v.ehi,e);}
    if(!n1){v.k=0;continue;}v.k=2;if(n1==N){Q q[2];for(int j=0;j<2;j++)q[j]=fit([&](D x,D y,D z){D s,e;G.ends(d,x,y,z,s,e);return j?e:s;},.1);v.del=0;for(int a=-1;a<2;a++)for(int b=-1;b<2;b++)for(int c=-1;c<2;c++){D z[2];G.ends(d,a,b,c,z[0],z[1]);for(int j=0;j<2;j++){const Q&p=q[j];v.del=max(v.del,fabs(z[j]-(p.b+p.x*a+p.y*b+p.z*c+p.xx*a*a+p.yy*b*b+p.zz*c*c+p.xy*a*b+p.xz*a*c+p.yz*b*c)));}}
      if(max(q[0].quad(),q[1].quad())/2+v.del<(dep_>=DMX?10*QT:QT)){v.k=1;v.s=q[0];v.e=q[1];}}}
  auto reg=[&](int kind,const Q&q,D del,D cf,long base){D p_=fabs(q.x),q_=fabs(q.y),pt=max(p_,q_),v=fabs(q.z),bh=q.b+(q.xx+q.yy)/3+G.kp*q.x/3+q.zz/2,ba=del+fabs(q.zz)/2+2*(fabs(q.xx)+fabs(q.yy))/3+fabs(q.xy)+fabs(q.xz)+fabs(q.yz)+fabs(G.kp)*p_/3+G.et*(p_+q_)+fabs(G.mq)*(p_/16+q_/8),chi=chord(v,pt)+law(p_,q_),lo=bh-v-p_-q_-ba,hi=bh+v+p_+q_+ba;long i0=(long)floor(lo),i1=(long)floor(hi);vector<D> t0{bh-q.z-i0},t1{bh+q.z-i0},ka{0};for(long i=i0+1;i<=i1;i++){t0.push_back(Lw(bh-q.z-i,pt)-chi/2);t1.push_back(Lw(bh+q.z-i,pt)-chi/2);ka.push_back(ba+chi/2);}D k1=del+fabs(q.zz)/2+G.et*(p_+fabs(q.xx))+fabs(G.kp*q.xz)/3+fabs(G.mq*q.xx)*.09;{D m=fabs(cf)*w*(i1-i0),h=fabs(cf)*w;D v[8]={del,fabs(q.zz)/2,2*(fabs(q.xx)+fabs(q.yy))/3,fabs(q.xy),fabs(q.xz)+fabs(q.yz),fabs(G.kp)*p_/3,G.et*(p_+q_),chi/2},u[8]={del,fabs(q.zz)/2,G.et*p_,G.et*fabs(q.xx),fabs(G.kp*q.xz)/3,0,0,0};for(int j=0;j<8;j++)BR[0][j]+=m*v[j],BR[1][j]+=h*u[j];}dep(C,kind,cf*w,i0,t0,t1,ka,k1);if(i0>base)run(C,cf*w,base,i0);else run(C,-cf*w,i0,base);};
  auto crude=[&](int kd,D cf,D sl,D sh,D el,D eh){if(eh<=sl)return;long i0=(long)floor(sl),i1=(long)floor(eh);vector<D> t,k;for(long i=i0;i<=i1;i++){D g=i==i0?sl:i,U=max(0.,eh-g)-max(0.,sl-g),L=max(0.,max(0.,el-g)-max(0.,sh-g));t.push_back((U+L)/2);D kk=(U-L)/2;if(i>i0){D Uh=max(0.,g-sl)-max(0.,g-eh),Lh=max(0.,max(0.,g-sh)-max(0.,g-el)),h=t[0]-t.back();kk=max(kk,max(Uh-h,h-Lh));}k.push_back(kk);}dep(C,kd,cf*w,i0,t,t,k,k[0]);};
  // arc of disk d on a piece: center phi (its variation is an error), half width sqrt(t), t = m + p x + v z in tiles^2 (the rest is an error)
  D sgT=-1;auto tang=[&](int d)->bool{auto phi=[&](D x,D y){D s,e;G.ends(d,x,y,0,s,e);return (s+e)/2;};auto th=[&](D x,D y,D z){D u=B.c+B.h*x,q=C.lev?sqrt(1+C.ds*(C.l+G.wid(x)*(1+y)/2)):1.,X=C.dk[d][0]+q*cos(u),Y=C.dk[d][1]+q*sin(u),r=C.rm+C.rh*z,R=sqrt(X*X+Y*Y),g=1-(r*r+R*R-q*q)/(2*r*R);return 2*g*(1+g/6)/C.c/C.c;};
    D fc=phi(0,0),df=0;for(int a=-1;a<2;a++)for(int b=-1;b<2;b++)df=max(df,fabs(phi(a,b)-fc));Q t=fit(th,.1);D v=fabs(t.z),p=max(fabs(t.x),PF*v),m=t.b+(t.xx+t.yy)/3,eT=fabs(t.y)+2*fabs(t.xx)/3+fabs(t.yy)+fabs(t.zz)+fabs(t.xy)+fabs(t.xz)+fabs(t.yz)+(p-fabs(t.x))/2;if(m+p+v+eT<=0)return true;
    auto sq=[](D x){return x>0?sqrt(x):0.;};D Pp=sq(m+v+p),Pm=sq(m-v+p),Mp=sq(m+v-p),Mm=sq(m-v-p),hm=sq(m+p+v+eT);D kq=fabs(t.x)>=p-1e-12?G.kp/t.x:0;auto K=[&](D T,D M,D d,D mz){auto F=[&](D T){return T>d?(1-kq*mz)*(T-d)*(T-d)*(2*T+d)/3+kq*2*((pow(T,5)-pow(d,5))/5-d*(pow(T,4)-pow(d,4))/4):0.;};return (F(T)-F(M))/(2*p);};D ek=kq==0?fabs(G.kp)*(Pp-Mm)/4:0;ek+=(G.et+fabs(G.mq)/6)*(Pp-Mm)/2;
    D hl=sq(m-p-v-eT);D e1=min(sq(eT),eT*(Pp-Mm)/(2*p)+.7*pow(eT,1.5)/p)+ek;long i0=(long)floor(fc-df-hm),i1=(long)floor(fc+df+hm);vector<D> t0,t1,k;for(long i=i0;i<=i1;i++){D d=i==i0?-1e9:i-fc,a=fabs(d);auto val=[&](D T,D M,D mz){return i==i0?2*K(T,M,0,mz):d>=0?K(T,M,a,mz):2*K(T,M,0,mz)-K(T,M,a,mz);};t0.push_back(val(t.z>0?Pm:Pp,t.z>0?Mm:Mp,m-t.z));t1.push_back(val(t.z>0?Pp:Pm,t.z>0?Mp:Mm,m+t.z));auto ch=[&](D d){return v/(4*p)*(1+fabs(G.kp))*(max(Pp,d)-max(Pm,d)+max(d,Mp)-max(d,Mm));};D c0=2*(ch(0)+e1);D U=(d>=0?max(0.,hm-a):2*hm-max(0.,hm-a)),L=(d>=0?max(0.,hl-a):2*hl-max(0.,hl-a));k.push_back(i==i0?min(c0,2*(hm-hl)):min(df+(d>=0?ch(a)+e1:c0),df+U-L));}
    dep(C,2,sgT*w,i0,t0,t1,k,k[0]);return true;};
  vector<Pr> dp;vector<char> dirty(act.size(),0),gone(act.size(),0);
  for(auto&p:prs){int i=ix[p.a],j=ix[p.b];Arc3&a=ar[i],&b=ar[j];if(!a.k||!b.k||gone[i]||gone[j])continue;D t=p.t;
    if(b.slo+t>=a.ehi||a.slo>=b.ehi+t)continue;
    bool so=max(a.shi,b.shi+t)<min(a.elo,b.elo+t); if(a.k==1&&b.k==1){Q g=b.s-a.e;g.b+=t;D sp=fabs(g.x)+fabs(g.y)+fabs(g.z)+g.quad()+a.del+b.del;if(g.b-sp>=0)continue;act[i].ce--;act[j].cs--;run(C,-w,C.base[p.a],C.base[p.b]+p.t);if(g.b+sp<=0)continue;
      D p_=fabs(g.x),q_=fabs(g.y),pt=max(p_,q_),bh=g.b+(g.xx+g.yy)/3+G.kp*g.x/3+g.zz/2,v=fabs(g.z),chi=chord(v,pt)+law(p_,q_),ka=a.del+b.del+fabs(g.zz)/2+2*(fabs(g.xx)+fabs(g.yy))/3+fabs(g.xy)+fabs(g.xz)+fabs(g.yz)+fabs(G.kp)*p_/3+G.et*(p_+q_)+fabs(G.mq)*(p_/16+q_/8)+chi/2,l0=Lw(bh-g.z,pt)-chi/2,l1=Lw(bh+g.z,pt)-chi/2,lm=max(l0,l1)+ka,lo=a.elo,hi=max(a.ehi,b.shi+t),mid=(a.elo+a.ehi)/2+max(0.,g.b)/2,es=(a.ehi-a.elo)/2;long i0=(long)floor(lo),i1=(long)floor(hi);vector<D> t0,t1,kk;for(long x=i0;x<=i1;x++){D th=x==i0?1:x<=a.elo?1:x<mid-.5*es?1:x>mid+.5*es?0:.5;t0.push_back(l0*th);t1.push_back(l1*th);kk.push_back(x==i0?ka:th==.5?lm/2+ka/2:lm+ka);}dep(C,1,w,i0,t0,t1,kk,ka);continue;}
    // an arc that may be empty: swallowed by the neighbor, or uncertain
    bool ab=a.k==2&&b.shi+t<=a.slo&&b.elo+t>=a.ehi&&b.k==1,ba=b.k==2&&a.shi<=b.slo+t&&a.elo>=b.ehi+t&&a.k==1;if(!(TG&2)||dep_==0){if(ab){gone[i]=1;continue;}if(ba){gone[j]=1;continue;}}else{if(ab&&act[i].cs==0){act[i].cs--;act[i].ce--;continue;}if(ba&&act[j].cs==0){act[j].cs--;act[j].ce--;continue;}}(void)so;dp.push_back(p);}
  vector<Pr> dq;for(auto&p:dp)if(!gone[ix[p.a]]&&!gone[ix[p.b]])dq.push_back(p);bool sp=dep_<DMX;
  if(sp&&!(TG&2))for(auto&p:dq)dirty[ix[p.a]]=dirty[ix[p.b]]=1;vector<Act> na;for(size_t i=0;i<act.size();i++){if(gone[i]||!ar[i].k)continue;if(sp&&ar[i].k==2&&!(TG&1))dirty[i]=1;if(dirty[i]){na.push_back(act[i]);continue;}
    if(ar[i].k==1){if(act[i].cs)reg(0,ar[i].s,ar[i].del,act[i].cs,C.base[act[i].d]);if(act[i].ce)reg(0,ar[i].e,ar[i].del,-act[i].ce,C.base[act[i].d]);}else{if(act[i].cs!=act[i].ce){fprintf(stderr,"coef %d %d\n",act[i].cs,act[i].ce);}if(!act[i].cs)continue;sgT=-act[i].cs;if(!TG||!tang(act[i].d))crude(2,sgT,ar[i].slo,ar[i].shi,ar[i].elo,ar[i].ehi);}}
  if(!sp)for(auto&p:dq){Arc3&a=ar[ix[p.a]],&b=ar[ix[p.b]];D t=p.t;crude(3,1,max(a.slo,b.slo+t),max(a.shi,b.shi+t),min(a.elo,b.elo+t),min(a.ehi,b.ehi+t));}
  if(na.size()||(sp&&dq.size())){if(TG&2){na.clear();for(auto&p:dq)for(int d:{p.a,p.b}){bool h=0;for(auto&z:na)h|=z.d==d;if(!h)na.push_back({d,0,0});}}Box b=B;b.h/=KS;D W=0;auto Fw=[&](D u){return B.t?u:(tan(u)-u)/C.ds-C.l*u;};for(int i=0;i<KS;i++){b.c=B.c+B.h*((2*i+1.)/KS-1);b.w=B.w*(Fw(b.c+b.h)-Fw(b.c-b.h))/(Fw(B.c+B.h)-Fw(B.c-B.h));W+=b.w;proc(C,b,na,dq,dep_+1);}}
}
extern "C" void ends(D a,D b,D u0,D u1,int na,int nb,D ds,int Ku,int Ks,int P,int DM,D SF,float*out,D*wt,D*info){
  int NS=2*nb,n=na;memset(out,0,sizeof(float)*9*NS*n);auto O=[&](int f,int s){return out+((size_t)f*NS+s)*n;};Ctx C;C.n=n;C.c=TP/na;C.ds=ds;C.rm=(a+b)/2;C.rh=(b-a)/2;int LR=(int)ceil((b+2.4)/S3)+1;
  for(int j=-LR;j<=LR;j++)for(int i=-2*LR;i<=2*LR;i++){D x=2*i+(j&1),y=j*S3,q=hypot(x,y);if(q>a-2.4&&q<b+2.4){C.dk.push_back({x,y});C.f0.push_back(atan2(y,x));C.base.push_back((long)floor(atan2(y,x)/C.c));}}int nd=C.dk.size();
  vector<Pr> prs;for(int i=0;i<nd;i++)for(int j=0;j<nd;j++)if(i!=j&&hypot(C.dk[i][0]-C.dk[j][0],C.dk[i][1]-C.dk[j][1])<2.1){long t=n*lrint((C.f0[i]-C.f0[j])/TP);D dl=C.f0[j]+TP*(t/n)-C.f0[i];if(dl>1e-9||(fabs(dl)<=1e-9&&i<j))prs.push_back({i,j,t});}
  for(int lev=0;lev<2;lev++)for(int l=0;l<nb;l++){int s=lev?nb+l:l;C.l=l;C.lev=lev;C.m0.assign(n,0.);C.m1=C.ad=C.rs=C.m0;D ulo=atan(sqrt(l*ds)),uhi=atan(sqrt((l+1)*ds));auto Fw=[&](D u){return (tan(u)-u)/ds-l*u;};vector<Box> bs;D x0=max(u0,min(u1,ulo)),x1=max(u0,min(u1,uhi));
   if(x1>x0+1e-12){auto wu=[&](D u){D t=tan(u);return t*t/ds-l;};int m=1;for(;m<64;m++){D em=0;for(int i=0;i<m;i++){D c=x0+(x1-x0)*(i+.5)/m,h=(x1-x0)/2/m,W=(Fw(c+h)-Fw(c-h))/(2*h);em=max(em,fabs((wu(c+h)+wu(c-h))/2/W-1)*(Fw(c+h)-Fw(c-h))/(Fw(x1)-Fw(x0)));}if(em<=ETM)break;}for(int i=0;i<m;i++){D c=x0+(x1-x0)*(i+.5)/m,h=(x1-x0)/2/m;bs.push_back({c,h,Fw(c+h)-Fw(c-h),0});}}if(u1>x1+1e-12)bs.push_back({(x1+u1)/2,(u1-x1)/2,u1-x1,1});
   D WW=0;for(auto&z:bs)WW+=z.w;wt[l]=WW/(u1-u0);if(WW<=0)continue;for(int i=0;i<n;i++)C.m0[i]=C.m1[i]=1;
   for(auto bz:bs){bz.w/=WW;if(bz.w<=1e-12)continue;vector<Act> ac;for(int d=0;d<nd;d++)ac.push_back({d,1,1});proc(C,bz,ac,lev?prs:vector<Pr>(),0);}
   for(int i=0;i<n;i++){O(0,s)[i]=C.m0[i];O(1,s)[i]=C.m1[i];O(2,s)[i]=C.ad[i];O(3,s)[i]=C.rs[i];}}
  for(int l=0;l<nb;l++)for(int i=0;i<n;i++){O(0,l)[i]-=O(0,nb+l)[i];O(1,l)[i]-=O(1,nb+l)[i];O(2,l)[i]+=O(2,nb+l)[i];O(3,l)[i]+=O(3,nb+l)[i];}info[0]=CNT[0];info[1]=CNT[1]+CNT[2];
}
