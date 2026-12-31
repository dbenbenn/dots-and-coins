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

// ideal.cpp: the least loss of a rule that never splits a region: node strings = exact tails at the two ends of the cell, error of every unit (end, arc, lens) = largest deviation from the chord in the distance, centered.
static int KP=0,CR=0;extern "C" void setcr(int k){CR=k;}static D BLK[4];extern "C" void settol(double){} extern "C" void setkp(int k){KP=k;}
extern "C" void ends(D a,D b,D u0,D u1,int na,int nb,D ds,int Ku,int Ks,int P,int DM,D SF,float*out,D*wt,D*info){
  int NS=2*nb,n=na;D c=TP/na;memset(out,0,sizeof(float)*9*NS*n);const int NX=24,NY=(DM>=0?16:16);
  auto wd=[&](int l,D u){D t=tan(u);return min(1.,max(0.,t*t/ds-l));};
  int LR=(int)ceil((b+2.4)/S3)+1;struct Dk{D x,y;};vector<Dk> dk;for(int j=-LR;j<=LR;j++)for(int i=-2*LR;i<=2*LR;i++){D x=2*i+(j&1),y=j*S3,q=hypot(x,y);if(q>a-2.4&&q<b+2.4)dk.push_back({x,y});}
  vector<array<int,2>> pr;for(size_t i=0;i<dk.size();i++)for(size_t j=i+1;j<dk.size();j++)if(hypot(dk[i].x-dk[j].x,dk[i].y-dk[j].y)<2.1)pr.push_back({(int)i,(int)j});
  auto mod=[&](long i){return (int)(((i%n)+n)%n);};D nE=0,nT=0,nV=0;
  auto O=[&](int f,int s){return out+((size_t)f*NS+s)*n;};
  for(int lev=0;lev<2;lev++)for(int l=0;l<nb;l++){vector<D> ux,wx;D W=0;for(int i=0;i<NX*4;i++){D u=u0+(i+.5)/(NX*4)*(u1-u0),w=wd(l,u);if(w>0){ux.push_back(u);wx.push_back(w);W+=w;}}wt[l]=W/(NX*4);if(W<=0)continue;for(auto&w:wx)w/=W;
    int my=lev?NY:1,m=ux.size()*my,nd=dk.size();vector<D> ws(m);vector<vector<D>> S(P+1),E(P+1);vector<vector<char>> K(P+1);
    for(int p=0;p<=P;p++){S[p].resize((size_t)nd*m);E[p].resize((size_t)nd*m);K[p].resize((size_t)nd*m);D r=a+(b-a)*p/P;for(size_t i=0;i<ux.size();i++)for(int v=0;v<my;v++){int k=i*my+v;ws[k]=wx[i]/my;D sg=lev?1+ds*(l+wd(l,ux[i])*(v+.5)/my):1;D cu=cos(ux[i]),su=sin(ux[i]);
      for(int q=0;q<nd;q++){Arc z=arc(dk[q].x,dk[q].y,r,sg,cu,su);D ref=atan2(dk[q].y,dk[q].x);D t=TP*rint(((z.s+z.e)/2-ref)/TP);S[p][(size_t)q*m+k]=(z.s-t)/c;E[p][(size_t)q*m+k]=(z.e-t)/c;K[p][(size_t)q*m+k]=z.k;}}}
    vector<D> m0(n,0.),m1(n,0.),ad(n,0.),rs(n,0.);D base=1;for(int i=0;i<n;i++)m0[i]=m1[i]=1;
    // unit: function with tails g_p(x), x integer in [i0,i1+1]; sgn
    auto unit=[&](auto sf,auto ef,D sg,bool one){D lo=1e9,hi=-1e9;for(int p=0;p<=P;p++)for(int k=0;k<m;k++){D x=sf(p,k),y=ef(p,k);if(one||y>x)lo=min(lo,one?y:x),hi=max(hi,y);}if(hi<lo)return;long i0=(long)floor(lo),i1=(long)floor(hi);int G=i1-i0+2;vector<D> T((P+1)*G,0.);
      for(int p=0;p<=P;p++)for(int g=0;g<G;g++){D t=0;for(int k=0;k<m;k++){D x=sf(p,k),y=ef(p,k);t+=ws[k]*(max(0.,y-i0-g)-(one?0.:max(0.,x-i0-g)));}T[p*G+g]=t;}
      vector<D> q0(G),q1(G);D mean=0;if(!one&&KP){/* node tails = midpoint rule on KP pieces of the directions, middle level; error = largest deviation from the chord of these */
        vector<D> Q(2*G,0.);int nu_=ux.size();for(int j=0;j<KP;j++){int a_=nu_*j/KP,b_=nu_*(j+1)/KP;if(a_>=b_)continue;D ww=0;for(int i=a_;i<b_;i++)ww+=wx[i];for(int e=0;e<2;e++){int p=e?P:0;/* midpoint between two samples: average of the neighbors */int k=((a_+b_)/2)*my+my/2;D x=sf(p,k),y=ef(p,k);if((b_-a_)%2==0&&(a_+b_)/2>0){int k2=k-my;x=(x+sf(p,k2))/2;y=(y+ef(p,k2))/2;}for(int g=0;g<G;g++)Q[e*G+g]+=ww*(max(0.,y-i0-g)-max(0.,x-i0-g));}}
        if(CR){/* no cancellation inside a piece: weighted sum over the pieces of the largest deviation of a point */ vector<D> H(G,0.);int nu2=ux.size();for(int j=0;j<KP;j++){int a_=nu2*j/KP,b_=nu2*(j+1)/KP;if(a_>=b_)continue;D ww=0;for(int i=a_;i<b_;i++)ww+=wx[i];for(int g=0;g<G;g++){D v[2],M=0;for(int e=0;e<2;e++){int p=e?P:0,k=((a_+b_)/2)*my+my/2;v[e]=max(0.,ef(p,k)-i0-g)-max(0.,sf(p,k)-i0-g);}for(int p=0;p<=P;p++)for(int k=a_*my;k<b_*my;k++)M=max(M,fabs(max(0.,ef(p,k)-i0-g)-max(0.,sf(p,k)-i0-g)-(v[0]*(P-p)+v[1]*p)/P));H[g]+=ww*M;}}for(int g=0;g<G;g++){q0[g]=Q[g];q1[g]=Q[G+g];if(g==0)mean=H[0];else if(g<G-1)ad[mod(i0+g-1)]+=H[g];}}else for(int g=0;g<G;g++){D u=0;for(int p=0;p<=P;p++)u=max(u,fabs(T[p*G+g]-((D)(P-p)/P*Q[g]+(D)p/P*Q[G+g])));q0[g]=Q[g];q1[g]=Q[G+g];if(g==0)mean=u;else if(g<G-1)ad[mod(i0+g-1)]+=u;}
      }else for(int g=0;g<G;g++){D u=0,d=0;for(int p=0;p<=P;p++){D e=T[p*G+g]-((D)(P-p)/P*T[g]+(D)p/P*T[P*G+g]);u=max(u,e);d=min(d,e);}D cc=(u+d)/2,h=(u-d)/2;q0[g]=T[g]+cc;q1[g]=T[P*G+g]+cc;if(g==0){mean=h;}else if(g<G-1)ad[mod(i0+g-1)]+=h;}
      if(one){}rs[mod(i1)]+=mean;for(int g=0;g+1<G;g++){m0[mod(i0+g)]+=sg*(q0[g]-q0[g+1]);m1[mod(i0+g)]+=sg*(q1[g]-q1[g+1]);}};
    vector<char> ty(nd,0),cs(nd,0),ce(nd,0);for(int q=0;q<nd;q++){int cn=0;for(int p=0;p<=P;p++)for(int k=0;k<m;k++)cn+=K[p][(size_t)q*m+k]==1;ty[q]=cn==0?0:cn==(P+1)*m?1:2;}
    if(lev)for(auto&z:pr){int A=z[0],B=z[1];if(!ty[A]||!ty[B])continue;D t=n*rint((S[0][(size_t)A*m]+E[0][(size_t)A*m]-S[0][(size_t)B*m]-E[0][(size_t)B*m])/(2*n));if(S[0][(size_t)A*m]+E[0][(size_t)A*m]>S[0][(size_t)B*m]+E[0][(size_t)B*m]+2*t){swap(A,B);t=-t;} // A before B (B shifted by t)
        D dmin=1e9,dmax=-1e9;bool ord=true;for(int p=0;p<=P;p++)for(int k=0;k<m;k++){size_t i=(size_t)A*m+k,j=(size_t)B*m+k;D v=min(E[p][i],E[p][j]+t)-max(S[p][i],S[p][j]+t);if(!K[p][i]||!K[p][j])v=0;dmin=min(dmin,v);dmax=max(dmax,v);if(S[p][j]+t<S[p][i]||E[p][j]+t<E[p][i])ord=false;}
        if(dmax<=0)continue;if(dmin>0&&ord&&ty[A]==1&&ty[B]==1){ce[A]=1;cs[B]=1;continue;}
        nV++;unit([&](int p,int k){size_t i=(size_t)A*m+k,j=(size_t)B*m+k;return max(S[p][i],S[p][j]+t);},[&](int p,int k){size_t i=(size_t)A*m+k,j=(size_t)B*m+k;D s=max(S[p][i],S[p][j]+t),e=min(E[p][i],E[p][j]+t);return (!K[p][i]||!K[p][j]||e<s)?s:e;},1,false);}
    for(int q=0;q<nd;q++){if(!ty[q])continue;size_t o=(size_t)q*m;if(ty[q]==2){nT++;unit([&](int p,int k){return S[p][o+k];},[&](int p,int k){return E[p][o+k];},-1,false);continue;}
      long I[2]={0,0};for(int e=0;e<2;e++){auto&F=e?E:S;D lo=1e9;for(int p=0;p<=P;p++)for(int k=0;k<m;k++)lo=min(lo,F[p][o+k]);I[e]=(long)floor(lo);if(e?ce[q]:cs[q]){D hi=-1e9;continue;}nE++;unit([&](int p,int k){return F[p][o+k];},[&](int p,int k){return F[p][o+k];},e?-1:1,true);}
      for(int e=0;e<2;e++)if(!(e?ce[q]:cs[q])){long j=I[e];/* ones for tiles below: handled as a run from the canonical tile of the disk */ long z0=(long)floor((S[0][o]+E[0][o])/2);D v=e?-1:1;for(long i=min(j,z0);i<max(j,z0);i++){D x=(j>z0?1:-1)*v;m0[mod(i)]+=x;m1[mod(i)]+=x;}}
      }
    // cancelled ends: the run between the two disks
    if(lev)for(auto&z:pr){int A=z[0],B=z[1];(void)A;(void)B;}
    int s=lev?nb+l:l;
    // cancelled pairs: ones between the canonical tiles of the two disks (union of the arcs)
    if(lev)for(auto&z:pr){int A=z[0],B=z[1];if(ty[A]!=1||ty[B]!=1)continue;D t=n*rint((S[0][(size_t)A*m]+E[0][(size_t)A*m]-S[0][(size_t)B*m]-E[0][(size_t)B*m])/(2*n));if(S[0][(size_t)A*m]+E[0][(size_t)A*m]>S[0][(size_t)B*m]+E[0][(size_t)B*m]+2*t){swap(A,B);t=-t;}bool ok=true;for(int p=0;p<=P&&ok;p++)for(int k=0;k<m&&ok;k++){size_t i=(size_t)A*m+k,j=(size_t)B*m+k;if(!(min(E[p][i],E[p][j]+t)-max(S[p][i],S[p][j]+t)>0)||S[p][j]+t<S[p][i]||E[p][j]+t<E[p][i])ok=false;}if(!ok)continue;
        long za=(long)floor((S[0][(size_t)A*m]+E[0][(size_t)A*m])/2),zb=(long)floor((S[0][(size_t)B*m]+E[0][(size_t)B*m])/2)+(long)rint(t);for(long i=za;i<zb;i++){m0[mod(i)]-=1;m1[mod(i)]-=1;}}
    float*f0=O(0,s),*f1=O(1,s),*fd=O(2,s),*fr=O(3,s);for(int i=0;i<n;i++){f0[i]=m0[i];f1[i]=m1[i];fd[i]=ad[i];fr[i]=rs[i];}}
  for(int l=0;l<nb;l++)for(int i=0;i<n;i++){O(0,l)[i]-=O(0,nb+l)[i];O(1,l)[i]-=O(1,nb+l)[i];O(2,l)[i]+=O(2,nb+l)[i];O(3,l)[i]+=O(3,nb+l)[i];}
  info[0]=nE;info[1]=nT+1e-6*nV;
}
