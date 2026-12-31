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
// out[string][na] for each of 2*nb strings (D_l, N_l): m0 m1 dl rs w2 up gr nn lo ; returns weights (areas of Dl per bin, sum over the 12 half sectors of du dsig / 2, units 1)
static int MASK=31;static double TOL=1e-3;extern "C" void settol(double t){TOL=t;}
extern "C" void setmask(int m){MASK=m;}
extern "C" void ends(D a,D b,D u0,D u1,int na,int nb,D ds,int Ku,int Ks,int P,int DM,D SF,float*out,D*wt,D*info){
  int NS=2*nb,n=na;D c=TP/na;size_t sz=(size_t)NS*n;static thread_local vector<D> dg,qa,ra,re,pn;static thread_local vector<D> n2,dq,dr,hL,hU,rp;rp.assign(P*sz,0);hL.assign(sz,0);hU.assign(sz,0);
  // slots: string index: 0..nb-1 = M weighted for band l, nb..2nb-1 = N_l
  dg.assign((P+1)*sz,0);qa.assign((P+1)*sz,0);ra.assign(P*sz,0);re.assign(sz,0);dq.assign((P+1)*sz,0);dr.assign(P*sz,0);pn.assign((P+1)*sz,0);n2.assign((P+1)*sz,0);
  // measure of the bin x band inside the hexagon: density wd(u) = clamp(tan^2(u)/ds - l, 0, 1), J = its integral, exact
  auto wd=[&](int l,D u){D t=tan(u);return min(1.,max(0.,t*t/ds-l));};
  auto J=[&](int l,D x,D y){D p=atan(sqrt(l*ds)),q=atan(sqrt((l+1)*ds));auto F=[&](D u){return (tan(u)-u)/ds-l*u;};D s=0,lo=max(x,p),hi=min(y,q);if(hi>lo)s+=F(hi)-F(lo);lo=max(x,q);if(y>lo)s+=y-lo;return s;};
  vector<D> um(Ku),W(nb*Ku),sw(nb,0.);D ru=(u1-u0)/Ku/2;for(int k=0;k<Ku;k++){um[k]=u0+(2*k+1)*ru;for(int l=0;l<nb;l++){W[l*Ku+k]=J(l,um[k]-ru,um[k]+ru)/(2*ru);sw[l]+=W[l*Ku+k];}}
  for(int l=0;l<nb;l++)wt[l]=sw[l]/Ku;
  int LR=(int)ceil((b+2.4)/S3)+1;struct Dk{D x,y;};vector<Dk> dk;for(int j=-LR;j<=LR;j++)for(int i=-2*LR;i<=2*LR;i++){D x=2*i+(j&1),y=j*S3,q=hypot(x,y);if(q>a-2.4&&q<b+2.4)dk.push_back({x,y});}
  vector<array<int,2>> pr;for(size_t i=0;i<dk.size();i++)for(size_t j=i+1;j<dk.size();j++)if(hypot(dk[i].x-dk[j].x,dk[i].y-dk[j].y)<2.1)pr.push_back({(int)i,(int)j});
  auto mod=[&](long i){return (int)(((i%n)+n)%n);};
  auto dep=[&](D*d,D s,D e,D w){s/=c;e/=c;long i=(long)floor(s),j=(long)floor(e);if(i==j){d[mod(i)]+=w*(e-s);return;}d[mod(i)]+=w*(i+1-s);d[mod(j)]+=w*(e-j);for(long t=i+1;t<j;t++)d[mod(t)]+=w;};
  // error at the grid angles: tile index i means the grid angle (i+1)c (upper end of the tile)
  auto kink=[&](D*d,D*g_,D wg,D z,D s,D w){D lo=(z-s)/c,hi=(z+s)/c;for(long i=(long)ceil(lo);i<=(long)floor(hi);i++){D m=fabs(i-z/c),S=s/c;if(S>m){D v=w*(S-m)*(S-m)/(4*S);d[mod(i-1)]+=v;v=min(v,wg);g_[mod(i-1)]+=v;g_[mod(i)]+=v;}}};
  auto rng=[&](D*d,D*g_,D wg,D lo,D hi,D v){D v2=min(v,wg);for(long i=(long)ceil(lo/c);i<=(long)floor(hi/c);i++){d[mod(i-1)]+=v;g_[mod(i-1)]+=v2;g_[mod(i)]+=v2;}};
  // T(m) = mean over |x| <= a, |y| <= b of max(m + x + y, 0): exact for ends that are linear in (u, sig)
  auto tri=[](D m,D a,D b){if(a<b)swap(a,b);if(m>=a+b)return m;if(m<=-a-b)return 0.;auto c3=[](D x){return x>0?x*x*x:0.;};auto c2=[](D x){return x>0?x*x:0.;};if(b<1e-4*a)return a>1e-14?(c2(m+a)-c2(m-a))/(4*a):max(m,0.);return (c3(m+a+b)-c3(m+a-b)-c3(m-a+b)+c3(m-a-b))/(24*a*b);};
  auto half=[&](D*d,long i0,long i1,D z,D a,D b,D w){z/=c;a/=c;b/=c;D pr_=tri(z-i0,a,b);for(long i=i0;i<i1;i++){if(i+1<=z-a-b-1e-9){long j=min(i1,(long)floor(z-a-b));for(;i<j;i++)d[mod(i)]+=w;pr_=tri(z-j,a,b);i=j-1;continue;}D nx=tri(z-i-1,a,b);d[mod(i)]+=w*(pr_-nx);pr_=nx;if(nx==0)break;}};
  long nEnds=0,nSing=0; vector<Arc> A;
  int ND=dk.size();vector<Arc> C(9*(P+1));
  // One rule for a box (direction +-X, level +-Y, distance +-Z): end = quadratic model + remainder del. ev(p, iu, is) with p = 0, 1, 2 (a, middle, b).
  int LB=0;D UK=0;auto unit=[&](auto&&self,auto ev,int L,D w,int sgn,D cu0,D cs0,D hu,D hs,int dep_)->void{
    auto at=[&](vector<D>&v,int p){return v.data()+p*sz+(size_t)L*n;};D*RE=re.data()+(size_t)L*n;
    Arc g[3][3][3];int cn=0,wh=0;for(int p=0;p<3;p++)for(int i=0;i<3;i++)for(int j=0;j<3;j++){Arc z=g[p][i][j]=ev(p*P,cu0+hu*(i-1),cs0+hs*(j-1));cn+=z.k==1;wh+=z.k==2;}
    if(!cn&&!(wh&&wh<27)){if(wh){for(int p=0;p<=P;p++)for(int i=0;i<n;i++)at(dg,p)[i]+=sgn*w;D*a_=hL.data()+(size_t)L*n,*b_=hU.data()+(size_t)L*n;for(int i=0;i<n;i++)a_[i]+=sgn*w,b_[i]+=sgn*w;}return;}
    D wa=wd(LB,UK+(cu0-hu)*ru),wb=wd(LB,UK+(cu0+hu)*ru),wm=wd(LB,UK+cu0*ru),wj=J(LB,UK+(cu0-hu)*ru,UK+(cu0+hu)*ru)/(2*hu*ru),kp=(wb-wa)/2/wj,et=SF*max(fabs((wa+wb)/2/wj-1),fabs(wm/wj-1)),bk=0;if(wa==0&&wb>0)et=max(et,1.);bool sing=cn<27;D ref=0;for(auto&x:g)for(auto&y:x)for(auto&z:y)if(z.k==1)ref=(z.s+z.e)/2;for(auto&x:g)for(auto&y:x)for(auto&z:y)if(z.k==1){D t=TP*rint(((z.s+z.e)/2-ref)/TP);z.s-=t;z.e-=t;}
    struct M{D b,x,y,v,xx,yy,zz,xy,xz,yz,del,kd;}m[2];D bad=0,bx=0,by=0;
    if(!sing)for(int E=0;E<2;E++){auto V=[&](int p,int i,int j){return (E?g[p+1][i+1][j+1].e:g[p+1][i+1][j+1].s)/c;};M&q=m[E];q.b=V(0,0,0);q.x=(V(0,1,0)-V(0,-1,0))/2;q.y=(V(0,0,1)-V(0,0,-1))/2;q.v=(V(1,0,0)-V(-1,0,0))/2;q.xx=(V(0,1,0)+V(0,-1,0))/2-q.b;q.yy=(V(0,0,1)+V(0,0,-1))/2-q.b;q.zz=(V(1,0,0)+V(-1,0,0))/2-q.b;
        q.xy=(V(0,1,1)-V(0,1,-1)-V(0,-1,1)+V(0,-1,-1))/4;q.xz=(V(1,1,0)-V(1,-1,0)-V(-1,1,0)+V(-1,-1,0))/4;q.yz=(V(1,0,1)-V(1,0,-1)-V(-1,0,1)+V(-1,0,-1))/4;
        q.del=0;for(int p=-1;p<2;p++)for(int i=-1;i<2;i++)for(int j=-1;j<2;j++)q.del=max(q.del,fabs(V(p,i,j)-(q.b+q.x*i+q.y*j+q.v*p+q.xx*i*i+q.yy*j*j+q.zz*p*p+q.xy*i*j+q.xz*i*p+q.yz*j*p)));for(int t=0;t<14;t++){D x,y,z;if(t<6){D v=t&1?.5:-.5;x=t/2==0?v:0;y=t/2==1?v:0;z=t/2==2?(t&1?1:-1)*(P>1?D(P/2)/P:0.):0;}else{x=t&1?.5:-.5;y=t&2?.5:-.5;z=(t&4?1:-1)*(P>1?D(P/2)/P:0.);} // between the nodes
            Arc a_=ev((int)lrint(P+z*P),cu0+hu*x,cs0+hs*y);if(a_.k!=1){q.del=1e3;break;}D k_=TP*rint(((a_.s+a_.e)/2-ref)/TP),v=((E?a_.e:a_.s)-k_)/c;q.del=max(q.del,fabs(v-(q.b+q.x*x+q.y*y+q.v*z+q.xx*x*x+q.yy*y*y+q.zz*z*z+q.xy*x*y+q.xz*x*z+q.yz*y*z)));}
        q.del*=(MASK&8?1:0)*SF;{D pm=fabs(q.x)+fabs(q.xz),qm=fabs(q.y)+fabs(q.yz);q.kd=fabs(kp)*pm/3+et*(pm+qm);q.del+=et*(pm+fabs(q.xx)); /* finding 9; the mean k (p + xz z)/3 is in z0 and lo_ */bk=max(bk,3*et*fabs(q.x)+q.kd);}bad=max(bad,q.del);bx=max(bx,fabs(q.xx));by=max(by,fabs(q.yy));}
    if(!sing&&dep_>=DM&&w*bad>50*TOL)sing=true; // square-root behavior left at full depth: treat like a tangency
    if(dep_<DM&&(sing||w*(bad+(bx+by+bk)/3)>TOL)){bool N_=L>=nb,su=!N_||sing||max(bx,bk)>by/2,ss=N_&&(sing||by>max(bx,bk)/2);int a=su?2:1,b=ss?2:1;D jt=su?J(LB,UK+(cu0-hu)*ru,UK+(cu0+hu)*ru):1;for(int i=0;i<a;i++)for(int j=0;j<b;j++)if(D ww=su?w*(jt>0?J(LB,UK+(cu0+hu*(i-1))*ru,UK+(cu0+hu*i)*ru)/jt:0)/b:w/b;ww>0)self(self,ev,L,ww,sgn,su?cu0+hu*(i-.5):cu0,ss?cs0+hs*(j-.5):cs0,su?hu/2:hu,ss?hs/2:hs,dep_+1);return;}
    D*HL=hL.data()+(size_t)L*n,*HU=hU.data()+(size_t)L*n;
    if(sing){nSing++;static thread_local vector<D> t0,t1,tv;t0.assign(n,1e9);t1.assign(n,-1e9);
      for(int p=0;p<=P;p++){tv.assign(n,0.);Arc z=ev(2*p,cu0,cs0);if(z.k==1)dep(tv.data(),z.s,z.e,sgn*w);else if(z.k==2)for(int i=0;i<n;i++)tv[i]=sgn*w;D*G=at(dg,p);for(int i=0;i<n;i++){G[i]+=tv[i];t0[i]=min(t0[i],tv[i]);t1[i]=max(t1[i],tv[i]);}}
      static thread_local vector<D> te;te.assign(n,0.);D rs_=0;long last=0;
      auto un=[&](Arc z){D t=TP*rint(((z.s+z.e)/2-ref)/TP);z.s-=t;z.e-=t;return z;};
      for(int p=0;p<P;p++){Arc A0=un(ev(2*p,cu0,cs0)),A1=un(ev(2*p+2,cu0,cs0));D es=0,ee=0,el=0,lo=1e9,hi=-1e9;for(int o=0;o<3;o++)for(int i=-1;i<2;i++)for(int j=-1;j<2;j++){Arc z=un(ev(2*p+o,cu0+hu*i,cs0+hs*j));D x=z.s-((2-o)*A0.s+o*A1.s)/2,y=z.e-((2-o)*A0.e+o*A1.e)/2;es=max(es,fabs(x));ee=max(ee,fabs(y));el=max(el,fabs(x-y));if(z.k==1)lo=min(lo,z.s),hi=max(hi,z.e);}
        if(hi<lo||!(MASK&1))continue;D gp=max(fabs(A1.s-A0.s),fabs(A1.e-A0.e))/c/4,er=SF*w*max(max(es,ee),el)/c+w*gp,tl=SF*w*el/c;rs_=max(rs_,tl);last=(long)floor(hi/c);long i0=(long)floor(lo/c);if(last-i0>=n)last=i0+n-1;for(long i=i0;i<=last;i++){at(ra,p)[mod(i)]+=er;te[mod(i)]=max(te[mod(i)],min(w,2*er));}for(long i=i0;i<=last;i++)at(pn,p)[mod(i)]+=w*2*min(1.,c/max(hi-lo,c));at(rp,p)[mod(last)]+=tl;}
      for(int i=0;i<n;i++){D l=t0[i]-te[i],u=t1[i]+te[i];HL[i]+=sgn>0?max(l,0.):max(l,-w);HU[i]+=sgn>0?min(u,w):min(u,0.);}return;}
    nEnds+=2;
    static thread_local vector<D> cl,ch;long I0[2],I1[2];vector<D>*tmp[2];static thread_local vector<D> tA[2];
    for(int E=0;E<2;E++){M&q=m[E];D sg=E?sgn*w:-sgn*w;D z0[33],ax[33],ay[33];for(int p=0;p<=P;p++){D e=2.*p/P-1;z0[p]=q.b+e*q.v+e*e*q.zz+(q.xx+q.yy)/3+kp*(q.x+e*q.xz)/3;ax[p]=fabs(q.x+e*q.xz);ay[p]=fabs(q.y+e*q.yz);}
      D dq_=(MASK&4?1:0)*(2*(fabs(q.xx)+fabs(q.yy))/3+fabs(q.xy))+q.kd,lo=1e300,hi=-1e300;for(int p=0;p<=P;p++){lo=min(lo,z0[p]-ax[p]-ay[p]);hi=max(hi,z0[p]+ax[p]+ay[p]);}D zc=(MASK&16?1:0)*fabs(q.zz)/(P*P),pad=dq_+q.del+zc;lo-=pad;hi+=pad;
      long i0=(long)floor(lo),i1=(long)floor(hi);I0[E]=i0;I1[E]=i1;
      auto Ph=[&](D t,D a,D b){if(a<b)swap(a,b);auto c2=[](D x){return x>0?x*x:0.;};if(a<1e-12)return t>0?1.:0.;if(b<1e-4*a)return min(1.,max(0.,(t+a)/(2*a)));return (c2(t+a+b)-c2(t+a-b)-c2(t-a+b)+c2(t-a-b))/(8*a*b);};
      D cr=fabs(q.xz)+fabs(q.yz),va=fabs(q.v+kp*q.xz/3),V=(va+cr)/P; bool mono=va>cr; // V: half the travel per sub-interval; mono: the end moves the same way in the whole box (findings 7, 8)
      static thread_local vector<D> Tn,Fn;int W_=i1-i0+2;Tn.assign((P+1)*W_,0);Fn.assign((P+1)*W_,0);for(int p=0;p<=P;p++)for(int k=0;k<W_;k++){Tn[p*W_+k]=tri(z0[p]-i0-k,ax[p],ay[p]);Fn[p*W_+k]=Ph(z0[p]-i0-k,ax[p],ay[p]);}
      auto&H=tA[E];H.assign(2*W_,0.);
      for(int k=0;k+1<W_;k++){D l=1e9,u=-1e9;long i=i0+k;for(int p=0;p<=P;p++){D v=Tn[p*W_+k]-Tn[p*W_+k+1];at(dg,p)[mod(i)]+=sg*v;l=min(l,v);u=max(u,v);}{D x=pad+(mono?0:V);l=max(0.,l-x);u=min(1.,u+x);}HL[mod(i)]+=sg>0?sg*l:sg*u;HU[mod(i)]+=sg>0?sg*u:sg*l;}
      for(int p=0;p<P;p++)for(int k=1;k+1<W_;k++){D s_=fabs(Tn[(p+1)*W_+k]-Tn[p*W_+k]),fa=min(Fn[p*W_+k],Fn[(p+1)*W_+k]),fb=max(Fn[p*W_+k],Fn[(p+1)*W_+k]),gap=V/2; // chord error: tangents with brackets for both end slopes
            if(mono){D X=max(0.,s_-max(2*(va-cr)*fa,2*va-2*(va+cr)*(1-fa))/P),Y=max(0.,min(2*(va+cr)*fb,2*va-2*(va-cr)*(1-fb))/P-s_);gap=min(V/2,X+Y>0?X*Y/(X+Y):0.);}
            if(!(MASK&2))gap=0;
          at(ra,p)[mod(i0+k-1)]+=w*(gap+dq_+q.del+zc);}
      RE[mod(i1)]+=w*(q.del+zc);for(int p=0;p<=P;p++)for(long i=i0;i<=i1;i++)at(pn,p)[mod(i)]+=w*max(0.,min(1.,(min(hi,(D)i+1)-max(lo,(D)i))/max(hi-lo,1e-300)));}
    {long s=I0[0],e=I0[1];D v=e>s?sgn*w:-sgn*w;for(long i=min(s,e);i<max(s,e);i++){for(int p=0;p<=P;p++)at(dg,p)[mod(i)]+=v;HL[mod(i)]+=v;HU[mod(i)]+=v;}}
  };
  vector<D> rn(2*P+1);for(int p=0;p<=2*P;p++)rn[p]=a+(b-a)*p/(2*P); /* even = nodes */
  for(int k=0;k<Ku;k++){D uk=um[k];UK=uk;
    { // level 1 (M), the same for all bands up to the weight: computed once per band with weight (few disks, cheap enough)
      for(int l=0;l<nb;l++){D w=W[l*Ku+k]/max(sw[l],1e-300);if(W[l*Ku+k]<=0)continue;LB=l;for(int p=0;p<=P;p++){D*z=dg.data()+p*sz+(size_t)l*n;for(int i=0;i<n;i++)z[i]+=w;}for(int i=0;i<n;i++)hL[(size_t)l*n+i]+=w,hU[(size_t)l*n+i]+=w;
        for(auto&d:dk)unit(unit,[&](int p,D iu,D){return arc(d.x,d.y,rn[p],1.,cos(uk+iu*ru),sin(uk+iu*ru));},l,w,-1,0,0,1,0,0);}}
    for(int l=0;l<nb;l++){D wl=W[l*Ku+k];if(wl<=0)continue;LB=l;D w=wl/max(sw[l],1e-300)/Ks;
      for(int p=0;p<=P;p++){D*z=dg.data()+p*sz+(size_t)(nb+l)*n;for(int i=0;i<n;i++)z[i]+=w*Ks;}for(int i=0;i<n;i++)hL[(size_t)(nb+l)*n+i]+=w*Ks,hU[(size_t)(nb+l)*n+i]+=w*Ks;
      for(int v=0;v<Ks;v++){auto sg=[&](D iu,D is){D c_=cos(uk+iu*ru),h=1/(c_*c_)-1,wd=min(1.,max(0.,h/ds-l));return 1+ds*(l+wd*(v+.5+.5*is)/Ks);};
        for(auto&d:dk)unit(unit,[&](int p,D iu,D is){return arc(d.x,d.y,rn[p],sg(iu,is),cos(uk+iu*ru),sin(uk+iu*ru));},nb+l,w,-1,0,0,1,1,0);
        for(auto&q:pr)unit(unit,[&](int p,D iu,D is){D s=sg(iu,is),cu=cos(uk+iu*ru),su=sin(uk+iu*ru);Lens z=lens(arc(dk[q[0]].x,dk[q[0]].y,rn[p],s,cu,su),arc(dk[q[1]].x,dk[q[1]].y,rn[p],s,cu,su));return Arc{z.s,z.e,z.k};},nb+l,w,1,0,0,1,1,0);}}}
  // D = M - N
  for(int l=0;l<nb;l++)for(int i=0;i<n;i++){size_t a_=(size_t)l*n+i,b_=(size_t)(nb+l)*n+i;D x=hL[a_]-hU[b_],y=hU[a_]-hL[b_];hL[a_]=x;hU[a_]=y;}
  for(int l=0;l<nb;l++){for(int p=0;p<=P;p++){D*M=dg.data()+p*sz+(size_t)l*n,*N=M+(size_t)nb*n;for(int i=0;i<n;i++)M[i]-=N[i];M=qa.data()+p*sz+(size_t)l*n;N=M+(size_t)nb*n;for(int i=0;i<n;i++)M[i]+=N[i];M=dq.data()+p*sz+(size_t)l*n;N=M+(size_t)nb*n;for(int i=0;i<n;i++)M[i]+=N[i];M=pn.data()+p*sz+(size_t)l*n;N=M+(size_t)nb*n;for(int i=0;i<n;i++)M[i]+=N[i];if(p<P){M=ra.data()+p*sz+(size_t)l*n;N=M+(size_t)nb*n;for(int i=0;i<n;i++)M[i]+=N[i];M=dr.data()+p*sz+(size_t)l*n;N=M+(size_t)nb*n;for(int i=0;i<n;i++)M[i]+=N[i];}}
    D*M=re.data()+(size_t)l*n,*N=M+(size_t)nb*n;for(int i=0;i<n;i++)M[i]+=N[i];for(int p=0;p<P;p++){D*M=rp.data()+p*sz+(size_t)l*n,*N=M+(size_t)nb*n;for(int i=0;i<n;i++)M[i]+=N[i];}}
  auto O=[&](int f,int s){return out+((size_t)f*NS+s)*n;};D worst=0;
  for(int s=0;s<NS;s++){float*m0=O(0,s),*m1=O(1,s),*dl=O(2,s),*rs=O(3,s),*w2=O(4,s),*up=O(5,s),*gr=O(6,s),*nn=O(7,s),*lw=O(8,s);if(sw[s%nb]<=0){for(int f=0;f<9;f++)memset(O(f,s),0,4*n);continue;}
    vector<D> ad(n,0.),de(n,0.);D*rr=re.data()+(size_t)s*n;for(int i=0;i<n;i++){D q=0;for(int p=0;p<P;p++)q=max(q,rp[p*sz+(size_t)s*n+i]);rr[i]+=q;}auto g=[&](int p,int i){return dg[p*sz+(size_t)s*n+i];};auto e=[&](int p,int i){D t=(D)p/P;return g(p,i)-(1-t)*g(0,i)-t*g(P,i);};
    for(int i=0;i<n;i++){D q=0,r=0;for(int p=0;p<=P;p++)q=max(q,qa[p*sz+(size_t)s*n+i]);for(int p=0;p<P;p++)r=max(r,ra[p*sz+(size_t)s*n+i]);ad[i]=q+r;q=r=0;for(int p=0;p<=P;p++)q=max(q,dq[p*sz+(size_t)s*n+i]);for(int p=0;p<P;p++)r=max(r,dr[p*sz+(size_t)s*n+i]);de[i]=q+r;}
    for(int i=0;i<n;i++)de[i]=ad[(i+n-1)%n]+ad[i];vector<char> z(n);for(int i=0;i<n;i++){bool t=ad[i]<1e-9&&rr[i]<1e-9;for(int p=0;p<=P&&t;p++)t=fabs(e(p,i))<1e-9;z[i]=t;}
    int st=0;while(st<n&&!z[st])st++;vector<D> E(P+1,0.);for(int i=0;i<n;i++)dl[i]=rs[i]=0;
    for(int j=0;j<n;j++){int i=(st+j)%n;D M=0;for(int p=0;p<=P;p++){E[p]+=e(p,i);M=max(M,fabs(E[p]));}int nx=(i+1)%n;bool end=(z[i]&&z[nx])||j==n-1;if(end){rs[i]+=M;fill(E.begin(),E.end(),0.);dl[i]=ad[i];}else dl[i]=M+ad[i];rs[i]+=rr[i];}
    for(int i=0;i<n;i++){D lo=1,hi=0,gg=0,pm=0;int im=(i+n-1)%n,ip=(i+1)%n;D d=de[i]+rr[i];for(int p=0;p<=P;p++){D v=g(p,i);lo=min(lo,v);hi=max(hi,v);gg=max(gg,max(fabs(g(p,ip)-v),fabs(g(p,im)-v)));pm=max(pm,pn[p*sz+(size_t)s*n+i]);}
      {size_t t=(size_t)s*n;lo=min(1.,max(0.,max(hL[t+i],lo-d)));hi=max(0.,min(1.,min(hU[t+i],hi+d)));if(lo<1e-7)lo=0;if(hi<1e-7)hi=0;if(hi>1-1e-7)hi=1;if(lo>1-1e-7)lo=1;}if(d<1e-9&&hi<1e-9)hi=0;m0[i]=g(0,i);lw[i]=lo;m1[i]=g(P,i);up[i]=hi;w2[i]=lo<=.5&&hi>=.5?.5:hi<.5?hi:lo;if(w2[i]<1e-9)w2[i]=0;gr[i]=min(1.,gg+d+max(de[ip]+rr[ip],de[im]+rr[im]));if(gr[i]<1e-7)gr[i]=0;nn[i]=pm;}}
  info[0]=nEnds;info[1]=nSing;
}
