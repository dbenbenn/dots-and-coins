// ends.cpp: strings of one distance cell [a,b] for one direction bin [u0,u1], from arc ends, with explicit error terms (see exact/README.md).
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
static inline Arc arc(D lx,D ly,D r,D sg,D cu,D su){D q=sqrt(sg),x=lx+q*cu,y=ly+q*su,R=sqrt(x*x+y*y);if(r>=R+q||R>=r+q)return{0,0,0};if(r+R<=q)return{0,0,2};D c=(r*r+R*R-sg)/(2*r*R);c=c>1?1:c<-1?-1:c;D f=atan2(y,x),p=acos(c);return{f-p,f+p,1};}
struct Lens{D s,e;int k;};
static inline Lens lens(const Arc&a,const Arc&b){if(!a.k||!b.k)return{0,0,0};if(a.k==2)return{b.s,b.e,b.k};if(b.k==2)return{a.s,a.e,a.k};D d=TP*rint((a.s+a.e-b.s-b.e)/(2*TP));D s=max(a.s,b.s+d),e=min(a.e,b.e+d);return e>s?Lens{s,e,1}:Lens{0,0,0};}
// out[string][na] for each of 2*nb strings (D_l, N_l): m0 m1 dl rs w2 up gr nn lo ; returns weights (areas of Dl per bin, sum over the 12 half sectors of du dsig / 2, units 1)
static int MASK=31;static double TOL=1e-3;extern "C" void settol(double t){TOL=t;}
extern "C" void setmask(int m){MASK=m;}
extern "C" void ends(D a,D b,D u0,D u1,int na,int nb,D ds,int Ku,int Ks,int P,int DM,D SF,float*out,D*wt,D*info){
  int NS=2*nb,n=na;D c=TP/na;size_t sz=(size_t)NS*n;static thread_local vector<D> dg,qa,ra,re,pn;static thread_local vector<D> n2,dq,dr;
  // slots: string index: 0..nb-1 = M weighted for band l, nb..2nb-1 = N_l
  dg.assign((P+1)*sz,0);qa.assign((P+1)*sz,0);ra.assign(P*sz,0);re.assign(sz,0);dq.assign((P+1)*sz,0);dr.assign(P*sz,0);pn.assign((P+1)*sz,0);n2.assign((P+1)*sz,0);
  vector<D> um(Ku),W(nb*Ku),sw(nb,0.);D ru=(u1-u0)/Ku/2;for(int k=0;k<Ku;k++){um[k]=u0+(2*k+1)*ru;D h=1/pow(cos(um[k]),2)-1;for(int l=0;l<nb;l++){W[l*Ku+k]=min(1.,max(0.,h/ds-l));sw[l]+=W[l*Ku+k];}}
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
  auto unit=[&](auto&&self,auto ev,int L,D w,int sgn,D cu0,D cs0,D hu,D hs,int dep_)->void{ // ev(p, iu, is) -> interval at distance node p, u offset iu in {-1,0,1}, sig offset is; L = string slot
    D*dgL=dg.data()+(size_t)L*n;auto at=[&](vector<D>&v,int p){return v.data()+p*sz+(size_t)L*n;};
    Arc g[65][9];bool any=false,all=true;for(int p=0;p<=P;p++){static const D o[9][2]={{0,0},{-1,0},{1,0},{0,-1},{0,1},{-.5,0},{.5,0},{0,-.5},{0,.5}};for(int q=0;q<9;q++){Arc z=ev(p,cu0+hu*o[q][0],cs0+hs*o[q][1]);g[p][q]=z;any|=z.k==1;}}
    if(dep_<DM){bool sing=false;D mu=0,ms=0;for(int p=0;p<=P;p++){int cn=0;for(int q=0;q<5;q++)cn+=g[p][q].k==1;sing|=cn&&cn<5;
        if(cn==5)for(int E=0;E<2;E++){auto v=[&](int q){return E?g[p][q].e:g[p][q].s;};auto dd=[&](int a,int b){D x=v(a)+v(b)-2*v(0);return fabs(x-TP*rint(x/TP));};mu=max(mu,dd(1,2));ms=max(ms,dd(3,4));}}
      bool cu=(mu+ms)/6*w/c>TOL;if(sing||cu){bool N_=L>=nb,su=!N_||sing||mu>ms/2,ss=N_&&(sing||ms>mu/2);int a=su?2:1,b=ss?2:1;for(int i=0;i<a;i++)for(int j=0;j<b;j++)self(self,ev,L,w/(a*b),sgn,su?cu0+hu*(i-.5):cu0,ss?cs0+hs*(j-.5):cs0,su?hu/2:hu,ss?hs/2:hs,dep_+1);return;}}
    if(!any){if(g[0][0].k==2)for(int p=0;p<=P;p++)for(int i=0;i<n;i++)at(dg,p)[i]+=sgn*w;return;}
    D ref=0;for(int p=0;p<=P;p++)for(int q=0;q<5;q++)if(g[p][q].k==1){ref=(g[p][q].s+g[p][q].e)/2;p=P;break;}
    for(int p=0;p<=P;p++)for(int q=0;q<9;q++)if(g[p][q].k==1){D t=TP*rint(((g[p][q].s+g[p][q].e)/2-ref)/TP);g[p][q].s-=t;g[p][q].e-=t;}
    for(int p=0;p<=P;p++){Arc z=g[p][0];int cn=0;for(int q=0;q<5;q++)cn+=g[p][q].k==1;
      if(cn==5){D as=fabs(g[p][2].s-g[p][1].s)/2,bs=fabs(g[p][4].s-g[p][3].s)/2,ae=fabs(g[p][2].e-g[p][1].e)/2,be=fabs(g[p][4].e-g[p][3].e)/2;long i0=(long)floor((z.s-as-bs)/c)-1,i1=(long)ceil((z.e+ae+be)/c)+1;D me=(g[p][1].e+g[p][2].e+g[p][3].e+g[p][4].e-4*z.e)/6,ms=(g[p][1].s+g[p][2].s+g[p][3].s+g[p][4].s-4*z.s)/6;half(at(dg,p),i0,i1,z.e+me,ae,be,sgn*w);half(at(dg,p),i0,i1,z.s+ms,as,bs,-sgn*w);}
      else if(z.k==1)dep(at(dg,p),z.s,z.e,sgn*w);else if(z.k==2)for(int i=0;i<n;i++)at(dg,p)[i]+=sgn*w;}
    D k4m[2]={0,0},kpos[2]={0,0};
    for(int p=0;p<=P;p++){int cn=0,wh=0;for(int q=0;q<5;q++){cn+=g[p][q].k==1;wh+=g[p][q].k==2;}
      if(cn==5){for(int E=0;E<2;E++){auto v=[&](int q){return E?g[p][q].e:g[p][q].s;};D z=v(0),bu=(v(2)-v(1))/2,bs=(v(4)-v(3))/2,ku=fabs(v(1)+v(2)-2*z)/6,ks=fabs(v(3)+v(4)-2*z)/6,kk=(MASK&16?1:0)*SF*(ku+ks+sqrt(ku*ks)),s=fabs(bu)+fabs(bs)+3*kk,k4=(MASK&16?1:0)*SF*(fabs(v(1)+v(2)-2*z-4*(v(5)+v(6)-2*z))+fabs(v(3)+v(4)-2*z-4*(v(7)+v(8)-2*z)))/6;nEnds++;
          rng(at(qa,p),at(dq,p),w,z-s,z+s,w*kk/c);k4m[E]=max(k4m[E],w*k4/c);kpos[E]=z;
          D lo=(z-s)/c,hi=(z+s)/c;for(long i=(long)floor(lo);i<=(long)floor(hi);i++){D f=(min(hi,(D)i+1)-max(lo,(D)i))/max(hi-lo,1e-300);at(pn,p)[mod(i)]+=w*f;}}}
      else if(cn){nSing++; // tangency or vertex: enclosure by the extreme lengths
        D lmax=0,lmin=1e9,lo=1e9,hi=-1e9;for(int q=0;q<5;q++){D len=g[p][q].k==1?g[p][q].e-g[p][q].s:0;lmax=max(lmax,len);lmin=min(lmin,len);if(g[p][q].k==1){lo=min(lo,g[p][q].s);hi=max(hi,g[p][q].e);}}
        D er=(MASK&1?1:0)*SF*w*(lmax-lmin)/2/c;for(long i=(long)floor(lo/c);i<=(long)floor(hi/c);i++){at(qa,p)[mod(i)]+=er,at(dq,p)[mod(i)]+=min(w,2*er);at(pn,p)[mod(i)]+=w*2*min(1.,c/max(hi-lo,c));}re[(size_t)L*n+mod((long)floor(hi/c))]+=er/(P+1);}}
    for(int E=0;E<2;E++)if(k4m[E]>0)re[(size_t)L*n+mod((long)floor(kpos[E]/c))]+=k4m[E];
    for(int p=0;p<P;p++){const Arc&x=g[p][0],&y=g[p+1][0];const Arc*x9=g[p];bool cnt5=true;for(int q=0;q<5;q++)cnt5&=g[p][q].k==1;if(x.k==1&&y.k==1){for(int E=0;E<2;E++){D z0=E?x.e:x.s,z1=E?y.e:y.s,d=fabs(z1-z0),m=(z0+z1)/2;if(MASK&8){auto V=[&](int q){return E?x9[q].e:x9[q].s;};D sp=cnt5?max(fabs(V(2)-V(1)),fabs(V(4)-V(3)))/2:0,sm=cnt5?(fabs(V(2)-V(1))+fabs(V(4)-V(3)))/2:0;if(sp>d/4)rng(at(ra,p),at(dr,p),w,min(z0,z1)-sm,max(z0,z1)+sm,w*d*d/(16*sp)/c);else kink(at(ra,p),at(dr,p),w,m,d/2+1e-15,2*w);} // chord error of a kink at an angle inside the swept interval: <= g(1-g)d <= d/4
            int p0=min(max(p-1,0),max(P-2,0));if(P>=2&&g[p0][0].k==1&&g[p0+1][0].k==1&&g[p0+2][0].k==1){auto v=[&](int q){return E?g[p0+q][0].e:g[p0+q][0].s;};D k2=(MASK&16?1:0)*SF*fabs(v(0)+v(2)-2*v(1))/8/c*w;re[(size_t)L*n+mod((long)floor(m/c))]+=k2/P;rng(at(ra,p),at(dr,p),w,min(z0,z1),max(z0,z1),k2);}}}
      else if(x.k==1||y.k==1){const Arc&z=x.k==1?x:y;D len=z.e-z.s,er=(MASK&2?1:0)*SF*w*len/2/c;nSing++;for(long i=(long)floor(z.s/c);i<=(long)floor(z.e/c);i++)at(ra,p)[mod(i)]+=er,at(dr,p)[mod(i)]+=min(w,2*er);re[(size_t)L*n+mod((long)floor(z.e/c))]+=er;}}
  };
  vector<D> rn(P+1);for(int p=0;p<=P;p++)rn[p]=a+(b-a)*p/P;
  for(int k=0;k<Ku;k++){D uk=um[k];
    { // level 1 (M), the same for all bands up to the weight: computed once per band with weight (few disks, cheap enough)
      for(int l=0;l<nb;l++){D w=W[l*Ku+k]/max(sw[l],1e-300);if(W[l*Ku+k]<=0)continue;for(int p=0;p<=P;p++){D*z=dg.data()+p*sz+(size_t)l*n;for(int i=0;i<n;i++)z[i]+=w;}
        for(auto&d:dk)unit(unit,[&](int p,D iu,D){return arc(d.x,d.y,rn[p],1.,cos(uk+iu*ru),sin(uk+iu*ru));},l,w,-1,0,0,1,0,0);}}
    for(int l=0;l<nb;l++){D wl=W[l*Ku+k];if(wl<=0)continue;D w=wl/max(sw[l],1e-300)/Ks;
      for(int p=0;p<=P;p++){D*z=dg.data()+p*sz+(size_t)(nb+l)*n;for(int i=0;i<n;i++)z[i]+=w*Ks;}
      for(int v=0;v<Ks;v++){auto sg=[&](D iu,D is){D c_=cos(uk+iu*ru),h=1/(c_*c_)-1,wd=min(1.,max(0.,h/ds-l));return 1+ds*(l+wd*(v+.5+.5*is)/Ks);};
        for(auto&d:dk)unit(unit,[&](int p,D iu,D is){return arc(d.x,d.y,rn[p],sg(iu,is),cos(uk+iu*ru),sin(uk+iu*ru));},nb+l,w,-1,0,0,1,1,0);
        for(auto&q:pr)unit(unit,[&](int p,D iu,D is){D s=sg(iu,is),cu=cos(uk+iu*ru),su=sin(uk+iu*ru);Lens z=lens(arc(dk[q[0]].x,dk[q[0]].y,rn[p],s,cu,su),arc(dk[q[1]].x,dk[q[1]].y,rn[p],s,cu,su));return Arc{z.s,z.e,z.k};},nb+l,w,1,0,0,1,1,0);}}}
  // D = M - N
  for(int l=0;l<nb;l++){for(int p=0;p<=P;p++){D*M=dg.data()+p*sz+(size_t)l*n,*N=M+(size_t)nb*n;for(int i=0;i<n;i++)M[i]-=N[i];M=qa.data()+p*sz+(size_t)l*n;N=M+(size_t)nb*n;for(int i=0;i<n;i++)M[i]+=N[i];M=dq.data()+p*sz+(size_t)l*n;N=M+(size_t)nb*n;for(int i=0;i<n;i++)M[i]+=N[i];M=pn.data()+p*sz+(size_t)l*n;N=M+(size_t)nb*n;for(int i=0;i<n;i++)M[i]+=N[i];if(p<P){M=ra.data()+p*sz+(size_t)l*n;N=M+(size_t)nb*n;for(int i=0;i<n;i++)M[i]+=N[i];M=dr.data()+p*sz+(size_t)l*n;N=M+(size_t)nb*n;for(int i=0;i<n;i++)M[i]+=N[i];}}
    D*M=re.data()+(size_t)l*n,*N=M+(size_t)nb*n;for(int i=0;i<n;i++)M[i]+=N[i];}
  auto O=[&](int f,int s){return out+((size_t)f*NS+s)*n;};D worst=0;
  for(int s=0;s<NS;s++){float*m0=O(0,s),*m1=O(1,s),*dl=O(2,s),*rs=O(3,s),*w2=O(4,s),*up=O(5,s),*gr=O(6,s),*nn=O(7,s),*lw=O(8,s);if(sw[s%nb]<=0){for(int f=0;f<9;f++)memset(O(f,s),0,4*n);continue;}
    vector<D> ad(n,0.),de(n,0.);D*rr=re.data()+(size_t)s*n;auto g=[&](int p,int i){return dg[p*sz+(size_t)s*n+i];};auto e=[&](int p,int i){D t=(D)p/P;return g(p,i)-(1-t)*g(0,i)-t*g(P,i);};
    for(int i=0;i<n;i++){D q=0,r=0;for(int p=0;p<=P;p++)q=max(q,qa[p*sz+(size_t)s*n+i]);for(int p=0;p<P;p++)r=max(r,ra[p*sz+(size_t)s*n+i]);ad[i]=q+r;q=r=0;for(int p=0;p<=P;p++)q=max(q,dq[p*sz+(size_t)s*n+i]);for(int p=0;p<P;p++)r=max(r,dr[p*sz+(size_t)s*n+i]);de[i]=q+r;}
    vector<char> z(n);for(int i=0;i<n;i++){bool t=ad[i]<1e-9&&rr[i]<1e-9;for(int p=0;p<=P&&t;p++)t=fabs(e(p,i))<1e-9;z[i]=t;}
    int st=0;while(st<n&&!z[st])st++;vector<D> E(P+1,0.);for(int i=0;i<n;i++)dl[i]=rs[i]=0;
    for(int j=0;j<n;j++){int i=(st+j)%n;D M=0;for(int p=0;p<=P;p++){E[p]+=e(p,i);M=max(M,fabs(E[p]));}int nx=(i+1)%n;bool end=(z[i]&&z[nx])||j==n-1;if(end){rs[i]+=M;fill(E.begin(),E.end(),0.);dl[i]=0;}else dl[i]=M+ad[i];rs[i]+=rr[i];}
    for(int i=0;i<n;i++){D lo=1,hi=0,gg=0,pm=0;int im=(i+n-1)%n,ip=(i+1)%n;D d=de[i]+rr[i];for(int p=0;p<=P;p++){D v=g(p,i);lo=min(lo,v);hi=max(hi,v);gg=max(gg,max(fabs(g(p,ip)-v),fabs(g(p,im)-v)));pm=max(pm,pn[p*sz+(size_t)s*n+i]);}
      lo=max(0.,lo-d);hi=min(1.,hi+d);if(d<1e-9&&hi<1e-9)hi=0;m0[i]=g(0,i);lw[i]=lo;m1[i]=g(P,i);up[i]=hi;w2[i]=lo<=.5&&hi>=.5?.5:hi<.5?hi:lo;if(w2[i]<1e-9)w2[i]=0;gr[i]=min(1.,gg+d+max(de[ip],de[im]));if(gr[i]<1e-9)gr[i]=0;nn[i]=pm;}}
  info[0]=nEnds;info[1]=nSing;
}
