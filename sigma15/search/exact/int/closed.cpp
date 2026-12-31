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
extern "C" void ends(D a,D b,D u0,D u1,int na,int nb,D ds,int Ku,int Ks,int P,int DM,D SF,float*out,D*wt,D*info){
  int NS=2*nb,n=na;D c=TP/na;memset(out,0,sizeof(float)*9*NS*n);auto mod=[&](long i){return (int)(((i%n)+n)%n);};auto O=[&](int f,int s){return out+((size_t)f*NS+s)*n;};
  D rm=(a+b)/2,rh=(b-a)/2;int LR=(int)ceil((b+2.4)/S3)+1;struct Dk{D x,y;};vector<Dk> dk;for(int j=-LR;j<=LR;j++)for(int i=-2*LR;i<=2*LR;i++){D x=2*i+(j&1),y=j*S3,q=hypot(x,y);if(q>a-2.4&&q<b+2.4)dk.push_back({x,y});}int nd=dk.size();
  vector<array<int,2>> pr;for(int i=0;i<nd;i++)for(int j=i+1;j<nd;j++)if(hypot(dk[i].x-dk[j].x,dk[i].y-dk[j].y)<2.1)pr.push_back({i,j});D nE=0,nT=0,nV=0;
  for(int lev=0;lev<2;lev++)for(int l=0;l<nb;l++){int s=lev?nb+l:l;vector<D> m0(n,0.),m1(n,0.),ad(n,0.),rs(n,0.);D ulo=atan(sqrt(l*ds)),uhi=atan(sqrt((l+1)*ds));auto Fw=[&](D u){return (tan(u)-u)/ds-l*u;};struct Bx{D c,h,w;int t;};vector<Bx> bs;
   {D x0=max(u0,min(u1,ulo)),x1=max(u0,min(u1,uhi));if(x1>x0+1e-12){auto wu=[&](D u){D t=tan(u);return t*t/ds-l;};int m=1;for(;m<64;m++){D em=0;for(int i=0;i<m;i++){D c=x0+(x1-x0)*(i+.5)/m,h=(x1-x0)/2/m,W=(Fw(c+h)-Fw(c-h))/(2*h);em=max(em,fabs((wu(c+h)+wu(c-h))/2/W-1)*(Fw(c+h)-Fw(c-h))/(Fw(x1)-Fw(x0)));}if(em<=ETM)break;}for(int i=0;i<m;i++){D c=x0+(x1-x0)*(i+.5)/m,h=(x1-x0)/2/m;bs.push_back({c,h,Fw(c+h)-Fw(c-h),0});}}if(u1>x1+1e-12)bs.push_back({(x1+u1)/2,(u1-x1)/2,u1-x1,1});}
   D WW=0;for(auto&z:bs)WW+=z.w;wt[l]=WW/(u1-u0);if(WW<=0)continue;
   for(auto&bz:bs){D w=bz.w/WW;if(w<=1e-12)continue;D uc=bz.c,uh=bz.h;int bx=bz.t;auto wid=[&](D x){if(bx)return 1.;D t=tan(uc+uh*x);return t*t/ds-l;};D Wm=bz.w/(2*uh),kp=bx?0:(wid(1)-wid(-1))/2/Wm,et=bx?0:max(fabs((wid(1)+wid(-1))/2/Wm-1),fabs(wid(0)/Wm-1));
    auto sg=[&](D x,D y){return lev?1+ds*(l+wid(x)*(1+y)/2):1.;};struct A{int k;Q s,e,phi,th;D del,x0,cs,ce;};vector<A> ar(nd);
    auto geo=[&](int d_,D x,D y,D z,D&R,D&f,D&G,D&q){D u=uc+uh*x;q=sqrt(sg(x,y));D X=dk[d_].x+q*cos(u),Y=dk[d_].y+q*sin(u),r=rm+rh*z;R=sqrt(X*X+Y*Y);f=atan2(Y,X);G=(r*r+R*R-q*q)/(2*r*R);D f0=atan2(dk[d_].y,dk[d_].x);f-=TP*rint((f-f0)/TP);};
    const int NX=TEST?40:0,NY=lev?20:1;
    auto deposit=[&](D sgn,long i0,const vector<D>&t0,const vector<D>&t1,const vector<D>&ka,D k1){int G=t0.size();for(int g=0;g<G;g++){D x0=t0[g]-(g+1<G?t0[g+1]:0),x1=t1[g]-(g+1<G?t1[g+1]:0);m0[mod(i0+g)]+=sgn*w*x0;m1[mod(i0+g)]+=sgn*w*x1;if(g)ad[mod(i0+g-1)]+=w*ka[g];}rs[mod(i0+G-1)]+=w*k1;};
    auto test=[&](int ty,auto sf,auto ef,bool one,long i0,const vector<D>&t0,const vector<D>&t1,const vector<D>&ka,D k1){int G=t0.size();LOSS[ty]+=w*k1;for(int g=1;g<G;g++)LOSS[ty]+=w*ka[g];ntot[ty]++;if(!TEST)return;for(int p=0;p<=4;p++){D z=-1+p*.5,m=0;vector<D> T(G+1,0.);for(int i=0;i<NX;i++)for(int j=0;j<NY;j++){D x=-1+(2*i+1.)/NX,y=NY>1?-1+(2*j+1.)/NY:0,ww=wid(x)/Wm/NX/NY;D S=one?0:sf(x,y,z),E=ef(x,y,z);m+=ww;for(int g=0;g<=G;g++)T[g]+=ww*(max(0.,E-i0-g)-(one?0:max(0.,S-i0-g)));}
        D de=T[0]-(t0[0]*(4-p)+t1[0]*p)/4,bad=fabs(de)-k1;if(T[G]>1e-9)bad=max(bad,T[G]);for(int g=1;g<G;g++){D e=T[g]-(t0[g]*(4-p)+t1[g]*p)/4;bad=max(bad,max(fabs(e),fabs(de-e))-ka[g]);}bad-=2e-3;if(bad>0)nbad[ty]++;worst[ty]=max(worst[ty],bad);}};
    for(int i=0;i<n;i++)m0[i]+=w,m1[i]+=w;
    for(int d_=0;d_<nd;d_++){A&v=ar[d_];v.cs=v.ce=1;v.k=0;D R,f,G,q,Gm=1e9,GM=-1e9;for(int i=-2;i<3;i++)for(int j=-2;j<3;j++)for(int k=-2;k<3;k++){geo(d_,i*.5,j*.5,k*.5,R,f,G,q);Gm=min(Gm,G);GM=max(GM,G);}if(Gm>=1)continue;
      geo(d_,0,0,0,R,f,G,q);v.phi=fit([&](D x,D y,D){D R,f,G,q;geo(d_,x,y,0,R,f,G,q);return f/c;},.1);v.k=2;if(GM<1&&Gm>-1){auto en=[&](int sgn){return [&,sgn](D x,D y,D z){D R,f,G,q;geo(d_,x,y,z,R,f,G,q);return (f+sgn*acos(G))/c;};};Q e=fit(en(1),.1),s_=fit(en(-1),.1);if((e-s_).quad()/2<QT){v.k=1;v.e=e;v.s=s_;v.del=0;for(int i=-1;i<2;i++)for(int j=-1;j<2;j++)for(int k=-1;k<2;k++){auto ev=[&](const Q&q){return q.b+q.x*i+q.y*j+q.z*k+q.xx*i*i+q.yy*j*j+q.zz*k*k+q.xy*i*j+q.xz*i*k+q.yz*j*k;};v.del=max(v.del,max(fabs(en(1)(i,j,k)-ev(e)),fabs(en(-1)(i,j,k)-ev(s_))));}v.del*=1.5;}}
      if(v.k==2)v.th=fit([&](D x,D y,D z){D R,f,G,q;geo(d_,x,y,z,R,f,G,q);D g=1-G;return 2*g*(1+g/6)/c/c;},.1);v.x0=floor(v.phi.b);}
    struct Tl{long i0;vector<D> t0,t1,ka;D k1;};
    auto endrule=[&](const Q&q,D del){D p_=fabs(q.x),q_=fabs(q.y),pt=max(p_,q_),v=fabs(q.z),bh=q.b+(q.xx+q.yy)/3+kp*q.x/3+q.zz/2,base=del+fabs(q.zz)/2+2*(fabs(q.xx)+fabs(q.yy))/3+fabs(q.xy)+fabs(q.xz)+fabs(q.yz)+fabs(kp)*p_/3+et*(p_+q_),chi=chord(v,pt)+law(p_,q_);Tl t;t.k1=del+fabs(q.zz)/2+et*(p_+fabs(q.xx))+fabs(kp*q.xz)/3;D lo=bh-v-p_-q_-base,hi=bh+v+p_+q_+base;t.i0=(long)floor(lo);long i1=(long)floor(hi);for(long i=t.i0;i<=i1;i++){D cc=i>t.i0?chi/2:0;t.t0.push_back(Lw(bh-q.z-i,pt)-cc);t.t1.push_back(Lw(bh+q.z-i,pt)-cc);t.ka.push_back(base+chi/2);}if(i1<t.i0)abort();t.t0[0]=bh-q.z-t.i0;t.t1[0]=bh+q.z-t.i0;return t;};
    auto E_=[&](int d_,int sgn){return [&,d_,sgn](D x,D y,D z){D R,f,G,q;geo(d_,x,y,z,R,f,G,q);return (f+sgn*acos(max(-1.,min(1.,G))))/c;};};
    auto tang=[&](int d_){A&v=ar[d_];const Q&t=v.th;D p_=fabs(t.x),q_=fabs(t.y),p=max(p_,q_),mi=min(p_,q_),vz=fabs(t.z),bh=t.b+(t.xx+t.yy)/3+t.zz/2,fc=v.phi.b+(v.phi.xx+v.phi.yy)/3,df=fabs(v.phi.x)+fabs(v.phi.y)+v.phi.quad();
      D eT=2*(fabs(t.xx)+fabs(t.yy))/3+fabs(t.xy)+fabs(t.xz)+fabs(t.yz)+fabs(t.zz)/2,sl=1/sqrt(2*p),e1=min(eT*sl,sqrt(eT))+.27*pow(mi,1.5)/p+et*sqrt(max(0.,bh+vz+p))*.5,g=.0494*pow(2*vz,1.5)/p,hm=sqrt(max(0.,bh+vz+p_+q_+eT+t.quad()));
      D kq=p_>=q_&&p_>0?kp/t.x:0;/* weight 1+kq(t-m) */ if(p_<q_)e1+=fabs(kp)*p_/3*sl;auto K=[&](D m,D d){auto Ph=[&](D u){D T=u>0?sqrt(u):0;if(T<=d)return 0.;return (1-kq*m)*(T-d)*(T-d)*(2*T+d)/3+kq*2*((pow(T,5)-pow(d,5))/5-d*(pow(T,4)-pow(d,4))/4);};return (Ph(m+p)-Ph(m-p))/(2*p);};D sh=0;auto al=[&](D m,D x){D d=x-fc;return d>=0?K(m,d):2*K(m,0)-K(m,-d);};
      Tl r;D lo=fc-df-hm-1e-6,hi=fc+df+hm+1e-6;r.i0=(long)floor(lo);long i1=(long)floor(hi);D two=(bh+vz>p)?2:1;/* gap of the second term only if m - p > 0 is reached */D cc=g/2*(two==1?1:0),gg=two==1?g/2:g;r.k1=2*(e1+gg);for(long i=r.i0;i<=i1;i++){D x=i==r.i0?fc-1e6:i;D cs=i>r.i0?(x>=fc?cc:cc):2*cc;r.t0.push_back(al(bh-t.z+sh,x)-cs);r.t1.push_back(al(bh+t.z+sh,x)-cs);r.ka.push_back(min(df+2*(e1+gg),2*hm));}return r;};
    if(lev)for(auto&z:pr){int A_=z[0],B_=z[1];if(!ar[A_].k||!ar[B_].k)continue;D t=n*rint((ar[A_].phi.b-ar[B_].phi.b)/n);if(ar[A_].phi.b>ar[B_].phi.b+t){swap(A_,B_);t=-t;}A&a_=ar[A_],&b_=ar[B_];
        if(a_.k==1&&b_.k==1){Q D_=b_.s-a_.e;D_.b+=t;D sp=fabs(D_.x)+fabs(D_.y)+fabs(D_.z)+D_.quad()+a_.del+b_.del;if(D_.b-sp>=0)continue;a_.ce-=1;b_.cs-=1;if(D_.b+sp<=0)continue;nV++;/* gap [e_a, max(e_a, s_b)] */Tl L=endrule(D_,a_.del+b_.del);D l0=0,l1=0;{D p_=fabs(D_.x),q_=fabs(D_.y),pt=max(p_,q_),bh=D_.b+(D_.xx+D_.yy)/3+kp*D_.x/3+D_.zz/2,cc=(chord(D_.z,pt)+law(p_,q_))/2;l0=Lw(bh-D_.z,pt)-cc;l1=Lw(bh+D_.z,pt)-cc;}
          D k1=L.ka[0],lm=max(max(l0,l1),0.)+k1;D es=fabs(a_.e.x)+fabs(a_.e.y)+fabs(a_.e.z)+a_.e.quad()+a_.del,lo=a_.e.b-es,hi=a_.e.b+es+max(0.,D_.b+sp);Tl r;r.i0=(long)floor(lo);long i1=(long)floor(hi);D mid=a_.e.b+max(0.,D_.b)/2; /* crude tails: fraction by position */
          for(long i=r.i0;i<=i1;i++){D th=i==r.i0?1:i<mid-.5*es?1:i>mid+.5*es?0:.5;r.t0.push_back(l0*th);r.t1.push_back(l1*th);r.ka.push_back(th==.5?lm/2+k1/2:lm);}r.k1=k1;deposit(1,r.i0,r.t0,r.t1,r.ka,r.k1);
          test(1,E_(A_,1),[&](D x,D y,D z){return max(E_(A_,1)(x,y,z),E_(B_,-1)(x,y,z)+t);},false,r.i0,r.t0,r.t1,r.ka,r.k1);continue;}
        // a tangent arc and its neighbor
        int T_=a_.k==2?A_:B_,U_=T_==A_?B_:A_;D tt=T_==A_?t:-t;A&v=ar[T_],&u=ar[U_];Tl r=tang(T_);const Q&q=v.th;D hm=sqrt(max(0.,q.b+fabs(q.x)+fabs(q.y)+fabs(q.z)+q.quad())),df=fabs(v.phi.x)+fabs(v.phi.y)+v.phi.quad(),lo=v.phi.b-df-hm,hi=v.phi.b+df+hm;auto rg=[&](const Q&q,int s){D e=fabs(q.x)+fabs(q.y)+fabs(q.z)+q.quad();return q.b+s*e;};
        D sl,sh,el,eh;if(u.k==1){sl=rg(u.s,-1)+tt-u.del;sh=rg(u.s,1)+tt+u.del;el=rg(u.e,-1)+tt-u.del;eh=rg(u.e,1)+tt+u.del;}else{const Q&q=u.th;D hh=sqrt(max(0.,q.b+fabs(q.x)+fabs(q.y)+fabs(q.z)+q.quad())),dd=fabs(u.phi.x)+fabs(u.phi.y)+u.phi.quad();sl=u.phi.b+tt-dd-hh;eh=u.phi.b+tt+dd+hh;sh=1e9;el=-1e9;}
        if(eh<=lo||sl>=hi)continue;auto lsf=[&,T_,U_,tt](D x,D y,D z){return max(E_(T_,-1)(x,y,z),E_(U_,-1)(x,y,z)+tt);};auto lef=[&,T_,U_,tt,lsf](D x,D y,D z){return max(lsf(x,y,z),min(E_(T_,1)(x,y,z),E_(U_,1)(x,y,z)+tt));};
        if(sh<=lo&&el>=hi){v.cs=0;continue;}nT+=1e-3;D lm=max(r.t0[0],r.t1[0])+r.k1;for(size_t i=0;i<r.t0.size();i++){r.t0[i]*=.5;r.t1[i]*=.5;r.ka[i]=r.ka[i]/2+lm/2;}r.k1=r.k1/2+lm/2;deposit(1,r.i0,r.t0,r.t1,r.ka,r.k1);test(3,lsf,lef,false,r.i0,r.t0,r.t1,r.ka,r.k1);}
    for(int d_=0;d_<nd;d_++){A&v=ar[d_];if(!v.k)continue;if(v.k==2){if(v.cs==0)continue;nT++;Tl r=tang(d_);deposit(-1,r.i0,r.t0,r.t1,r.ka,r.k1);test(2,E_(d_,-1),E_(d_,1),false,r.i0,r.t0,r.t1,r.ka,r.k1);continue;}
      long z0=(long)v.x0;for(int e=0;e<2;e++){D co=e?v.ce:v.cs;long at=z0;if(co!=0){nE++;Tl r=endrule(e?v.e:v.s,v.del);D sgn=e?-co:co;deposit(sgn,r.i0,r.t0,r.t1,r.ka,r.k1*fabs(co));test(0,E_(d_,e?1:-1),E_(d_,e?1:-1),true,r.i0,r.t0,r.t1,r.ka,r.k1);for(long i=min(r.i0,z0);i<max(r.i0,z0);i++){D x=(r.i0>z0?1:-1)*sgn*w;m0[mod(i)]+=x;m1[mod(i)]+=x;}}(void)at;}}
    if(lev)for(auto&z:pr){int A_=z[0],B_=z[1];if(ar[A_].k!=1||ar[B_].k!=1)continue;D t=n*rint((ar[A_].phi.b-ar[B_].phi.b)/n);if(ar[A_].phi.b>ar[B_].phi.b+t){swap(A_,B_);t=-t;}Q D_=ar[B_].s-ar[A_].e;D_.b+=t;D sp=fabs(D_.x)+fabs(D_.y)+fabs(D_.z)+D_.quad()+ar[A_].del+ar[B_].del;if(D_.b-sp>=0)continue;for(long i=(long)ar[A_].x0;i<(long)ar[B_].x0+(long)rint(t);i++){m0[mod(i)]-=w;m1[mod(i)]-=w;}}
   }
   float*f0=O(0,s),*f1=O(1,s),*fd=O(2,s),*fr=O(3,s);for(int i=0;i<n;i++){f0[i]=m0[i];f1[i]=m1[i];fd[i]=ad[i];fr[i]=rs[i];}}
  for(int l=0;l<nb;l++)for(int i=0;i<n;i++){O(0,l)[i]-=O(0,nb+l)[i];O(1,l)[i]-=O(1,nb+l)[i];O(2,l)[i]+=O(2,nb+l)[i];O(3,l)[i]+=O(3,nb+l)[i];}
  info[0]=nE;info[1]=nT+1e-6*nV;
}
