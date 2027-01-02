// cell7.h: the algorithm of the Lean checker, in double. Upper bound C + g.(dx, dw) of H (or of one corner) for all x = x0 + dx, w = w0 + dw of a cell.
// twelve half charts t in [0, 1/3] on a grid of G steps; every piece of [0, G] gets one of the rules: bad (0), P (constant), smooth, one end, gap.
#pragma once
#include <cstdio>
#include <cmath>
#include <algorithm>
#include <cstring>
#include <vector>
typedef double D; static const int G=16384; static const D T3G=1./(3*G),S3=sqrt(3.),KU=5e3*S3; static D K[9],KV[4][3],WA[2][3],SW[2];
struct V2{ D x,y; }; struct C4{ D a[4]; }; static inline D ip(V2 a,V2 b){ return a.x*b.x+3*a.y*b.y; }
static inline C4 operator+(const C4&a,const C4&b){ return {{a.a[0]+b.a[0],a.a[1]+b.a[1],a.a[2]+b.a[2],a.a[3]+b.a[3]}}; } static inline C4 operator*(D k,const C4&a){ return {{k*a.a[0],k*a.a[1],k*a.a[2],k*a.a[3]}}; }
struct Box{ D h1,h2; V2 g[2]; D r1,r2; D ext(const C4&c)const{ return h1*fabs(c.a[0])+h2*fabs(c.a[1])+fabs(c.a[2]*g[0].x+c.a[3]*g[0].y)+fabs(c.a[2]*g[1].x+c.a[3]*g[1].y)+r1*fabs(c.a[2])+r2*fabs(c.a[3]); } };
struct Ptn{ V2 p; int mx,mw; D D2; bool no0; int z0; }; // dp = mx dx + mw dw ; lattice point number z0 is known to be good
static inline C4 emb(const Ptn&P,V2 c){ return {{P.mx*c.x,P.mx*c.y,P.mw*c.x,P.mw*c.y}}; }
static inline C4 shp(const Ptn&P,V2 q){ return emb(P,{q.x,3*q.y}); } // functional ip(q, dp)
static const int LX[]={0,2,-2,1,-1,1,-1},LY[]={0,0,0,1,1,-1,-1};
static V2 AA[12],BB[12]; static D *TE[4],*TL[4],*TW; // tables: int_0 g_v, value g_v, int_0 1/w
static D W0(D t){ return 1+3*t*t; }
static void init7(){ static bool done=false; if(done) return; done=true; for(int k=0;k<12;k++){ V2 a{1,0},b{0,1}; if(k>=6) b.y=-1; for(int i=0;i<k%6;i++){ a={(a.x-3*a.y)/2,(a.x+a.y)/2}; b={(b.x-3*b.y)/2,(b.x+b.y)/2}; } AA[k]=a;BB[k]=b; }
  for(int l=0;l<3;l++){ WA[0][l]=K[3*l]-K[3*l+1]; WA[1][l]=K[3*l+1]-K[3*l+2]; KV[0][l]=K[3*l]; KV[1][l]=K[3*l]-WA[0][l]; KV[2][l]=K[3*l]-WA[1][l]; KV[3][l]=K[3*l+2]; } for(int i=0;i<2;i++) SW[i]=(WA[i][0]+WA[i][1]+WA[i][2])/36;
  TW=new D[G+1]; for(int v=0;v<4;v++){ TE[v]=new D[G+1]; TL[v]=new D[G+1]; } for(int v=0;v<4;v++) TE[v][0]=0; TW[0]=0; const int sb=8; auto g=[](int v,D t){ D w=W0(t),s=0; for(int l=0;l<3;l++) s+=KV[v][l]*std::max(0.,std::min((1+(l+1)/36.)/w,1.)-(1+l/36.)/w); return s; };
  for(int i=0;i<=G;i++){ for(int v=0;v<4;v++) TL[v][i]=g(v,i*T3G); if(i<G){ for(int v=0;v<4;v++){ D s=0; for(int u=0;u<sb;u++) s+=g(v,(i+(u+.5)/sb)*T3G); TE[v][i+1]=TE[v][i]+s*T3G/sb; } TW[i+1]=TW[i]+T3G/W0((i+.5)*T3G); } } }
static inline D Phi(const D*a,D g){ D s=0; for(int l=0;l<3;l++) s+=a[l]*std::min(1/36.,std::max(0.,g-(1+l/36.))); return s; }
struct SV{ D c,lo; C4 l; D sup; D ctr; };
static long NEV=0,NBIN=0;
struct End{ D T; C4 g; D r; bool ok; }; // affine end T + g.d, range r
struct Arc{ int pt,q; D lo,hi; End oL,oH,iL,iH; }; // outer (good side) and inner (bad side) versions of both ends, t units
struct Prof{ const Ptn*P; int k; int na; Arc a[7]; int nr; int r[7]; V2 q[7]; D N[7]; };
static thread_local const Box*BX;
static D ctrS(const Prof&F,int j,D t){ V2 v{AA[F.k].x+t*BB[F.k].x,AA[F.k].y+t*BB[F.k].y}; D a=2*ip(F.q[j],v); return a>1e-6?F.N[j]/a:1e3; } // tau
static int arg(const Prof&F,D t,D&S){ D b=1e3; int j=-1; for(int u=0;u<F.nr;u++){ D x=ctrS(F,F.r[u],t); if(x<b){ b=x;j=F.r[u]; } } S=b*b; return j; }
static SV sig(const Prof&F,int j,int i){ NEV++; SV o; if(j<0){ o.c=o.sup=o.ctr=99; o.lo=99; o.l={{0,0,0,0}}; return o; } D t=i*T3G; const Ptn&P=*F.P; V2 q=F.q[j],v{AA[F.k].x+t*BB[F.k].x,AA[F.k].y+t*BB[F.k].y}; D a=ip(q,v); C4 vs=shp(P,v); D ev=BX->ext(vs),am=a-ev; if(am<=1e-4){ o.c=o.sup=o.ctr=99; o.lo=0; o.l={{0,0,0,0}}; return o; }
  D tau=F.N[j]/(2*a); C4 l=(1/a)*(shp(P,q)+(-tau)*vs); D el=BX->ext(l),e=(P.D2+2*el*ev)/(2*am); o.ctr=tau*tau; o.c=(tau+e)*(tau+e)+el*el; o.l=(2*(tau+e))*l; o.sup=(tau+e+el)*(tau+e+el); D lo=std::max(0.,tau-el*a/am); o.lo=lo*lo; return o; }
// upper / lower bound of f(T + g.d) for the disc j
static D fbd(const Prof&F,int j,D T,const C4&g,bool up,bool isT){ const Ptn&P=*F.P; V2 q=F.q[j],A=AA[F.k],B=BB[F.k],v{A.x+T*B.x,A.y+T*B.y}; D N=F.N[j],s=sqrt(W0(T)),R1=3*T/s,c0=N*s-2*ip(q,v),ga=isT?BX->ext(g):0; C4 qs=shp(P,q); C4 L=(2*s)*qs+(-2)*shp(P,v); D b2=2*ip(q,B); if(isT) L=L+(N*R1-b2)*g; if(!isT) return up?c0+BX->ext(L)+P.D2*s:c0-BX->ext(L);
  D E1=2*BX->ext(qs),b=2*BX->ext(shp(P,B)); if(up) return c0+BX->ext(L)+1.5*ga*ga/s*(N+E1+P.D2)+E1*fabs(R1)*ga+P.D2*(s+fabs(R1)*ga)+b*ga;
  // lower: second order term nu (g.d)^2 with nu = .95 N, shifted by m
  D nu=.95*N,mu=0,gg=0; for(int i=0;i<4;i++){ mu+=L.a[i]*g.a[i]; gg+=g.a[i]*g.a[i]; } mu/=std::max(gg,1e-30); D m=-mu/(2*nu); m=std::max(-ga,std::min(ga,m)); L=L+(2*nu*m)*g; return c0-nu*m*m-BX->ext(L)-E1*fabs(R1)*ga-b*ga-E1*nu/N*ga*ga; }
static D slope(const Prof&F,int j,D T,const C4&g,D sg){ // lower bound of sg * f'(T+g.d); f' = |q+d|^2 h(t) - 2 ip(q+d,B), h = 3t/sqrt(w), h' = 3/w^1.5, |h''| <= 2.5 on [-.1, .5]
  const Ptn&P=*F.P; V2 q=F.q[j],B=BB[F.k]; D N=F.N[j],s=sqrt(W0(T)),ga=BX->ext(g),h=3*T/s,h1=3/(s*s*s); C4 qs=shp(P,q); D E1=2*BX->ext(qs); return sg*(N*h-2*ip(q,B))-BX->ext((N*h1)*g+(2*h)*qs+(-2)*shp(P,B))-(E1+P.D2)*3*ga-P.D2*fabs(h)-N*1.25*ga*ga; }
static long NF[8]; static D KT=1.3;
// end of the disc j near the root t (e=-1 left end, +1 right end) ; out: on the good side
static End mkend(const Prof&F,int j,D t,int e,bool out){ End E; E.ok=false; const Ptn&P=*F.P; V2 q=F.q[j],A=AA[F.k],B=BB[F.k]; D N=F.N[j],r=sqrt(N); V2 q1=q; D N1=N; C4 qs=shp(P,q); D er=BX->ext(qs)/r;
  if(out&&r>1.7){ D rt=std::min(std::min(r,2-.6*er),4-r-KT*er); if(rt<r){ D f=rt/r; q1={q.x*f,q.y*f}; N1=rt*rt; } } // tangent at a smaller radius
  // root for q1
  { D al=2*ip(q1,A),be=2*ip(q1,B),d=3*N1*(4-N1); if(d<=0) return E; D a_=3*N1*N1-be*be,sd=N1*sqrt(d); if(fabs(a_)<1e-9) return E; D x1=(al*be+sd)/a_,x2=(al*be-sd)/a_; auto fp=[&](D x){ return N1*3*x/sqrt(W0(x))-be; }; auto fv=[&](D x){ return fabs(N1*sqrt(W0(x))-al-be*x); }; bool g1=fv(x1)<1e-6&&fp(x1)*e>0,g2=fv(x2)<1e-6&&fp(x2)*e>0; if(!g1&&!g2) return E; t=g1?x1:x2; }
  D s=sqrt(W0(t)); V2 v{A.x+t*B.x,A.y+t*B.y}; D f1=N1*3*t/s-2*ip(q1,B); if(f1*e<=1e-3) return E; C4 g=(-1/f1)*((2*s)*shp(P,q1)+(-2)*shp(P,v)); D T=t; { V2 d{q.x-q1.x,q.y-q1.y}; T+=(-1/f1)*(2*s*ip(q1,d)-2*ip(v,d)); }
  D eta=0,ga=BX->ext(g); if(ga>.3) return E; D sl=std::max(fabs(N*3*T/sqrt(W0(T))-2*ip(q,B)),.02); D sg=out?e:-e; for(int it=0;it<6;it++){ D f=fbd(F,j,T+sg*eta,g,!out,true); if(out?f>=0:f<0){ E.ok=true; break; } eta+=std::max(fabs(f)/sl*1.1,1e-7); if(eta>.2) break; } E.T=T+sg*eta; E.g=g; E.r=ga; if(E.ok&&out&&slope(F,j,E.T,g,e)<0){ E.ok=false; NF[0]++; } return E; }
static void prof(const Ptn&P,int k,Prof&F){ F.P=&P; F.k=k; F.na=F.nr=0; V2 A=AA[k],B=BB[k],v1{A.x+B.x/3,A.y+B.y/3}; const D w1=4/3.,s1=sqrt(w1); C4 A4=shp(P,A),V4=shp(P,v1); D eA=BX->ext(A4),eV=BX->ext(V4); for(int j=0;j<7;j++){ V2 q{P.p.x+LX[j],P.p.y+LY[j]}; F.q[j]=q; D N=F.N[j]=ip(q,q); D a0=2*ip(q,A),a1=2*ip(q,v1),E1=2*BX->ext(shp(P,q)); if(N-E1<=std::max(a0+2*eA,a1+2*eV)*1.0001) F.r[F.nr++]=j; if(j==P.z0) continue; 
    // never bad: tangent of sqrt(w) at t = 1/6
    { const D tm=1/6.,sm=sqrt(W0(tm)); D l0=1/sm,l1=(1+3*tm/3)/sm; if((N-E1)*l0-a0-2*eA>=0&&(N-E1)*l1-a1-2*eV>=0) continue; }
    D f0=N-a0,f1=N*s1-a1; D r=sqrt(N),d=3*N*(4-N); Arc c; c.pt=0; c.q=j; D er=E1/2/std::max(r,1e-9); 
    D al=a0,be=2*ip(q,B); bool lo_in,hi_in; D x1=0,x2=0; bool real=d>0; if(real){ D a_=3*N*N-be*be,sd=N*sqrt(d); if(fabs(a_)<1e-9) a_=1e-9; x1=(al*be-sd)/a_; x2=(al*be+sd)/a_; if(x1>x2) std::swap(x1,x2); }
    if(f0<0&&f1<0){ c.lo=-9;c.hi=9; } else if(f0<0){ c.lo=-9; c.hi=(x1>0&&x1<1/3.)?x1:x2; } else if(f1<0){ c.hi=9; c.lo=(x2>0&&x2<1/3.)?x2:x1; } else if(real&&x1>0&&x2<1/3.&&al+be*(x1+x2)/2>0){ c.lo=x1;c.hi=x2; } else { // no arc at the center; possible on the cell
      if(r-er>=2) continue; D tt=(al>0?be/(3*al):9); if(al<=0&&al+be/3<=0) continue; if(!real){ c.lo=c.hi=tt; } else { // arc outside the chart, near an end
        D da=al>0?tt:1; if(da<=0){ c.lo=-9; c.hi=al>0?std::max(x1,x2):-1e-3; if(c.hi>0) c.hi=-1e-9; } else { c.hi=9; c.lo=(a1>0)?std::min(x1,x2):1; if(x1<1/3.&&x2>=1/3.) c.lo=x2; if(c.lo<1/3.) c.lo=1/3.+1e-9; } } }
    c.oL.ok=c.oH.ok=c.iL.ok=c.iH.ok=false; if(c.lo>-1){ c.oL=mkend(F,j,c.lo,-1,true); c.iL=mkend(F,j,c.lo,-1,false); } if(c.hi<1){ c.oH=mkend(F,j,c.hi,1,true); c.iH=mkend(F,j,c.hi,1,false); }
    if(c.lo>-1&&!c.oL.ok&&c.lo>1/3.+.02&&!(r-er<2&&r>2-3*er)) continue; F.a[F.na++]=c; } }
struct Out{ D c; C4 g; void add(const C4&o,D k){ for(int i=0;i<4;i++) g.a[i]+=k*o.a[i]; } };
struct Nt{ int full; D s,kp; }; // N term: full, or s S + kp / w
static Nt nt(const D*a,D sw,D lo,D hi,D wi,D wj,D Sm){ if(hi<=1) return {0,0,0}; if(lo>=std::min(wi,1+3/36.)) return {1,0,sw}; lo=std::min(lo,wi); hi=std::min(hi,wj); sw=(Phi(a,wi)/wi+Phi(a,wj)/wj)/2; const D iw=.5/wi+.5/wj; D cand[4]={a[0],a[1],a[2],(Phi(a,hi)-Phi(a,lo))/std::max(hi-lo,1e-9)}; D pt[6]={lo,hi,1,1+1/36.,1+2/36.,1+3/36.},bv=1e9; Nt b{0,0,0}; for(D s:cand){ D t=-1e9; for(D q:pt) if(q>=lo&&q<=hi) t=std::max(t,Phi(a,q)-s*q); D v=s*Sm+t*iw; if(v<bv){ bv=v; b={0,s,t}; } } if(bv>=sw) return {1,0,sw}; return b; }
static bool nofull=false;
struct VV{ D vi,vj; };
static D pos0(VV v,int i,int j){ return std::min((std::max(v.vi,0.)+std::max(v.vj,0.))/2*(j-i)*T3G,TE[3][i]-TE[3][j]); } // V+ or |K2| N N' // linear upper bound of V on the bin
static void terms(const SV*x,const SV*y,int i,int j,Nt&a,Nt&b,int&sw){ D wi=W0(i*T3G),wj=W0(j*T3G); D xl=std::min(x[0].lo,x[1].lo)*wi,xh=std::max(x[0].sup,x[1].sup)*wj,yl=std::min(y[0].lo,y[1].lo)*wi,yh=std::max(y[0].sup,y[1].sup)*wj; sw=(xl+xh<yl+yh); // larger one gets weight 0
  if(!sw){ a=nt(WA[0],SW[0],xl,xh,wi,wj,(x[0].c+x[1].c)/2); b=nt(WA[1],SW[1],yl,yh,wi,wj,(y[0].c+y[1].c)/2); } else { a=nt(WA[1],SW[1],xl,xh,wi,wj,(x[0].c+x[1].c)/2); b=nt(WA[0],SW[0],yl,yh,wi,wj,(y[0].c+y[1].c)/2); } }
static VV vbin(const Prof&X,const Prof&Y,int i,int j){ NBIN++; D S; D tm=.5*(i+j)*T3G; int p=arg(X,tm,S),q=arg(Y,tm,S); SV x[2]={sig(X,p,i),sig(X,p,j)},y[2]={sig(Y,q,i),sig(Y,q,j)}; Nt a,b; int sw; terms(x,y,i,j,a,b,sw); int v=0; if(a.full&&b.full) v=3; else if(a.full) v=sw?2:1; else if(b.full) v=sw?1:2; D h=(j-i)*T3G; auto val=[&](int e,int u){ D w=W0(u*T3G),r=-TL[v][u]; if(!a.full) r+=a.s*x[e].sup+a.kp/w; if(!b.full) r+=b.s*y[e].sup+b.kp/w; return r+.5*h*h; }; return {val(0,i),val(1,j)}; }
static bool TR=false;
static void prule(const Prof&X,const Prof&Y,int i,int j,Out&R){ if(j<=i) return; VV v=vbin(X,Y,i,j); R.c+=pos0(v,i,j); NF[1]++; }
static D vtrue(const Prof&X,const Prof&Y,D t){ D a,b; arg(X,t,a); arg(Y,t,b); D w=W0(t); a=std::min(a,1.)*w; b=std::min(b,1.)*w; return (Phi(WA[0],std::max(a,b))+Phi(WA[1],std::min(a,b)))/w; }
struct Opt7{ D tol; int wmin; int max; }; static Opt7 O7={.005,8,2048};
static void smooth(const Prof&X,const Prof&Y,int i,int j,D f0,D f1,Out&R){ if(j<=i) return; NBIN++; int m=(i+j)/2; D S,tm=.5*(i+j)*T3G,h=(j-i)*T3G; D fm=vtrue(X,Y,tm); int p=arg(X,tm,S),q=arg(Y,tm,S); SV x[2]={sig(X,p,i),sig(X,p,j)},y[2]={sig(Y,q,i),sig(Y,q,j)}; Nt a,b; int sw; terms(x,y,i,j,a,b,sw); int v=0; if(a.full&&b.full) v=3; else if(a.full) v=sw?2:1; else if(b.full) v=sw?1:2;
  D c=-(TE[v][j]-TE[v][i]),dw=TW[j]-TW[i]; if(!a.full) c+=a.s*h/2*(x[0].c+x[1].c)+a.kp*dw; if(!b.full) c+=b.s*h/2*(y[0].c+y[1].c)+b.kp*dw; D T=(f0+4*fm+f1)/6*h-(TE[0][j]-TE[0][i]); if((j-i>O7.max||(c-T)*KU>O7.tol)&&j-i>=2*O7.wmin){ smooth(X,Y,i,m,f0,fm,R); smooth(X,Y,m,j,fm,f1,R); return; }
  R.c+=c; if(!a.full&&a.s!=0){ R.add(x[0].l,a.s*h/2); R.add(x[1].l,a.s*h/2); } if(!b.full&&b.s!=0){ R.add(y[0].l,b.s*h/2); R.add(y[1].l,b.s*h/2); } }
// one end inside [i,j]; bad side right (e=1: the end is the lower end of an arc) or left (e=-1)
static bool onend(const Prof&X,const Prof&Y,int i,int j,const End&o,const End&in,int e,Out&R){ if(j<=i) return true; VV v=vbin(X,Y,i,j);if(TR) printf("     end e%d [%d %d] v %.3f %.3f o %d in %d T %.5f r %.5f\n",e,i,j,v.vi*KU,v.vj*KU,o.ok,in.ok,o.T,o.r); D h=(j-i)*T3G; D a=e>0?v.vi:v.vj,b=e>0?v.vj:v.vi; bool neg=a<=0&&b<=0; if(neg&&!o.ok){ NF[2]++; return true; } /* bound 0 */ if(!neg){ a=std::max(a,0.); b=std::max(b,0.); D k=TE[3][i]-TE[3][j]; if(!in.ok||(a+b)/2*h>3*k){ R.c+=std::min((a+b)/2*h,k); NF[3]++; return true; } } const End&E=neg?o:in;
  D Lc=e>0?E.T-i*T3G:j*T3G-E.T; D B=(b-a)/h; D c1,c0; if(B<=0){ D l=std::max(0.,Lc); c1=a+B*l; c0=-B*l*l/2; } else { D Lm=std::min(h,std::max(Lc+E.r,1e-9)); c1=a+B*Lm/2; c0=0; } if(neg&&c1*Lc+c0>0){ return true; } R.c+=c0+c1*Lc; R.add(E.g,e>0?c1:-c1); return true; }
static int gd(D t){ return std::max(0,std::min(G,(int)floor(t*3*G))); } static int gu(D t){ return std::max(0,std::min(G,(int)ceil(t*3*G))); }
static void corner(const Prof&X,const Prof&Y,Out&R){ Arc a[14]; int n=0; for(int i=0;i<X.na;i++){ a[n]=X.a[i]; a[n++].pt=0; } for(int i=0;i<Y.na;i++){ a[n]=Y.a[i]; a[n++].pt=1; } std::sort(a,a+n,[](const Arc&p,const Arc&q){ return p.lo<q.lo; });
  auto rng=[&](const End&o,const End&i,D c,D r,int&p,int&q){ D l=c,h=c; bool any=false; if(o.ok){ l=std::min(l,o.T-o.r); h=std::max(h,o.T+o.r); any=true; } if(i.ok){ l=std::min(l,i.T-i.r); h=std::max(h,i.T+i.r); any=true; } if(!any||(!o.ok)){ l=std::min(l,c-r); h=std::max(h,c+r); } p=gd(l); q=gu(h); };
  auto fix=[&](End E,int ia,int e){ // outer end of arc ia: all other arcs on the same side must be good there
    if(!E.ok) return E; for(int u=0;u<n;u++) if(u!=ia){ const End&F=e>0?a[u].oH:a[u].oL; D c=e>0?a[u].hi:a[u].lo,c0=e>0?a[ia].hi:a[ia].lo; if(e>0?c>c0:c<c0) continue; if(fabs(c)>1) continue; D s; if(F.ok){ s=e*(F.T-E.T)+BX->ext(F.g+(-1)*E.g); } else s=e*(c-E.T)+E.r+.1; if(s>0){ if(s>.1){ E.ok=false; return E; } E.T+=e*s; } } return E; };
  int pos=0; D cur=-1; int ia=-1; // current good gap starts at cur (end of arc ia)
  int u=0; auto wd=[&](const Arc&c){ return 4*sqrt(BX->h1+BX->h2+BX->g[0].x*0)*.7; };
  while(true){ // merge arcs that begin before cur
    int ib=-1; D b=9; for(int v=0;v<n;v++) if(a[v].lo>cur&&a[v].lo<b){ b=a[v].lo; ib=v; } if(cur<0){ for(int v=0;v<n;v++) if(a[v].lo<=0&&a[v].hi>cur){ cur=a[v].hi; ia=v; } if(cur>=0||ia>=0){ // extend
        bool ch=true; while(ch){ ch=false; for(int v=0;v<n;v++) if(a[v].lo<=cur&&a[v].hi>cur){ cur=a[v].hi; ia=v; ch=true; } } if(cur<0){ /* arc ends left of the chart */ int p,q; End o=fix(a[ia].oH,ia,1); rng(o,a[ia].iH,cur,wd(a[ia]),p,q); if(q>0) onend(X,Y,0,q,o,a[ia].iH,-1,R); pos=q; cur=0; ia=-2; } } else cur=0; if(cur>=1/3.&&ia>=0&&a[ia].hi>1) return; ib=-1; b=9; for(int v=0;v<n;v++) if(a[v].lo>cur&&a[v].lo<b){ b=a[v].lo; ib=v; } }
    // good gap (cur, b)
    int p0=pos,p1=pos,r0=G,r1=G; End oa,ob; oa.ok=ob.ok=false; if(ia>=0){ oa=fix(a[ia].oH,ia,1); rng(oa,a[ia].iH,cur,wd(a[ia]),p0,p1); p0=std::max(p0,pos); p1=std::max(p1,p0); } if(ib>=0){ ob=fix(a[ib].oL,ib,-1); rng(ob,a[ib].iL,b,wd(a[ib]),r0,r1); }
    if(ia>=0&&ib>=0&&r0<p1){ int i=p0,j=std::max(r1,p1); if(j>i){ VV v=vbin(X,Y,i,j); D m=std::max(v.vi,v.vj); if(m<=0){ if(oa.ok&&ob.ok&&ob.T>oa.T){ R.c+=m*(ob.T-oa.T); R.add(ob.g,m); R.add(oa.g,-m); } } else { R.c+=pos0(v,i,j); NF[4]++; } } }
    else { if(ia>=0) onend(X,Y,p0,p1,oa,a[ia].iH,-1,R); else p1=pos; if(ib>=0&&r0<p1) r0=p1; if(r1<r0) r1=r0; smooth(X,Y,p1,r0,vtrue(X,Y,p1*T3G),vtrue(X,Y,r0*T3G),R); if(ib>=0) onend(X,Y,r0,r1,ob,a[ib].iL,1,R); }
    if(ib<0) return; pos=std::max(r1,p1); cur=a[ib].hi; ia=ib; bool ch=true; while(ch){ ch=false; for(int v=0;v<n;v++) if(a[v].lo<=cur&&a[v].hi>cur){ cur=a[v].hi; ia=v; ch=true; } } if(a[ia].hi>1||cur>1/3.+.05) return; } }
static V2 red(V2 p){ V2 b=p; D m=1e9; D y=std::round(p.y); for(int j=(int)y-1;j<=y+1;j++){ D x=p.x-j; D i=std::round(x/2); V2 q{x-2*i,p.y-j}; D N=ip(q,q); if(N<m){ m=N;b=q; } } return b; }
static Out Hcell7(D x,D y,D a,D z,D hx,D hy,D ha,D hz,int single){ init7(); D c=cos(a),s=sin(a); Box B; B.h1=hx; B.h2=hy/S3; B.g[0]={-z*s*ha,z*c*ha/S3}; B.g[1]={c*hz,s*hz/S3}; D rho=.5*(z+hz)*ha*ha+ha*hz; B.r1=rho; B.r2=rho/S3; BX=&B; auto sq=[](D v){ return v*v; }; D dx=sqrt(hx*hx+hy*hy),dw=z*ha+hz+rho*1.5; V2 x0{x,y/S3},w0{z*c,z*s/S3};
  Ptn X{red(x0),1,0,dx*dx,false,-1},W{red(w0),0,1,dw*dw,false,-1},M{red({-w0.x,-w0.y}),0,-1,dw*dw,false,-1},Y{red({x0.x-w0.x,x0.y-w0.y}),1,-1,sq(dx+dw),false,-1};
  if(z-hz>=2-1e-12){ for(int k=0;k<7;k++){ if(fabs(W.p.x+LX[k]-w0.x)<1e-9&&fabs(W.p.y+LY[k]-w0.y)<1e-9) W.z0=k; if(fabs(M.p.x+LX[k]+w0.x)<1e-9&&fabs(M.p.y+LY[k]+w0.y)<1e-9) M.z0=k; } }
  Out R; memset(&R,0,sizeof R); static thread_local Prof FX,FW,FM,FY; for(int k=0;k<12;k++){ prof(X,k,FX); prof(W,k,FW); corner(FX,FW,R); if(!single){ prof(Y,k,FY); prof(M,k,FM); corner(FY,FM,R); corner(FX,FY,R); } } R.c*=KU; for(int i=0;i<4;i++) R.g.a[i]*=KU; return R; }
