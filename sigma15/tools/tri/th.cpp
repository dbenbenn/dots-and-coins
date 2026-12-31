// bbt: bb15 for a T that is linear between 1025 angles (box/tab/export3.py; no derivatives in the file: slopes from differences, maxima over the grid of angles; export3.py raises the kernels at the nodes by their chord error, EPS pays for the rounding of single precision).
// bb15 FILE.bin TARGET SECONDS THREADS [MAXCELLS=8] [test]: count boxes needed for Phi_T <= TARGET on all triangles with sides in [.001, 56] (floating point prototype of part D).
// Bound per corner, on a box that may span several cells of T: F(r,s,u) <= max over nodes of (F - linear), u either only through its range (mode 0) or expanded to second order at a
// grid point (mode 1); all slopes go into the one-side tables, plus a multiplier for a <= b + c. Subtrees in random order, so a partial run gives an estimate.
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <algorithm>
#include <random>
#include <atomic>
#include <map>
#include <array>
#include <omp.h>
#include <cstring>
using namespace std; typedef double D; typedef float f;
int m,NTH,BS,ZB,ng,MC=8; vector<D> nd,gx,gs; vector<int> cell,zix; vector<f> F,G,H,Fb,Hb,Z; vector<vector<D>> sp; vector<D> cg; D c0,target; const int BL=16; vector<f> cu; const D EPS=.0005; long FCAP=getenv("FCAP")?atol(getenv("FCAP")):1000000000; /* give up a subtree after FCAP unresolved boxes */ vector<array<D,3>> DU; /* DUMP=FILE: middles of unresolved boxes, at most 50 per subtree, as training triangles */ void dump(){if(!getenv("DUMP"))return;FILE*f=fopen(getenv("DUMP"),"w");for(auto&x:DU)fprintf(f,"%.12f %.12f %.12f\n",x[0],x[1],x[2]);fclose(f);printf("%zu unresolved boxes written\n",DU.size());} D CT=0,RT=4;
inline size_t pid(int i,int j){if(i<j)swap(i,j);return (size_t)i*(i+1)/2+j;}
static f rmax(const f*t,const f*b,int a,int e){f r=-1e30f;while(a<=e&&a%BL)r=max(r,t[a++]);while(a+BL-1<=e){r=max(r,b[a/BL]);a+=BL;}while(a<=e)r=max(r,t[a++]);return r;}
vector<D> tn; vector<int> SX,SM; vector<f> SZ; // split cells (state.py): row SX + a m + b of SZ, a = part of the larger index
void readsplit(FILE*fp){int k;if(fread(&k,4,1,fp)!=1)return;tn.resize(BS);SX.resize((size_t)BS*BS);SM.resize((size_t)BS*BS);SZ.resize((size_t)k*ZB);if(fread(tn.data(),8,BS,fp)!=(size_t)BS||fread(SX.data(),4,SX.size(),fp)!=SX.size()||fread(SM.data(),4,SM.size(),fp)!=SM.size()||fread(SZ.data(),4,SZ.size(),fp)!=SZ.size()){puts("read split");exit(1);}}
// largest raise over the distances [x0,x1] in T cell i and [y0,y1] in T cell j, angle bins z0..z1
f zcell(int i,int j,D x0,D x1,D y0,D y1,int z0,int z1){f z=0;auto run=[&](const f*p){for(int t=z0;t<=z1;t++)z=max(z,p[t]);};
  if(SM.empty()||SM[(size_t)i*BS+j]<2){run(&Z[((size_t)i*BS+j)*ZB]);return z;}
  int m=SM[(size_t)i*BS+j];size_t o=SX[(size_t)i*BS+j];if(i<j){swap(i,j);swap(x0,y0);swap(x1,y1);}
  auto pr=[&](int c,D v){return (v-tn[c])/(tn[c+1]-tn[c])*m;};auto lo=[&](int c,D v){return max(0,min(m-1,(int)floor(pr(c,v)-1e-7)));};auto hi=[&](int c,D v){return max(0,min(m-1,(int)floor(pr(c,v)+1e-7)));};
  for(int a=lo(i,x0);a<=hi(i,x1);a++)for(int b=lo(j,y0);b<=hi(j,y1);b++)run(&SZ[(o+a*m+b)*ZB]);return z;}
D sidemax(D lo,D hi,D x0,D k){ // max of S(x)+k(x-x0)
  int a=upper_bound(gx.begin(),gx.end(),lo)-gx.begin(),e=lower_bound(gx.begin(),gx.end(),hi)-gx.begin()-1; auto at=[&](int i,D x){i=max(1,min(i,ng-1));D w=(x-gx[i-1])/(gx[i]-gx[i-1]);return gs[i-1]*(1-w)+gs[i]*w+k*(x-x0);};
  D r=max(at(a,lo),at(e+1,hi)); if(a>e)return r; int n=e-a+1; if(n<=48){for(int i=a;i<=e;i++)r=max(r,gs[i]+k*(gx[i]-x0));return r;}
  int st=(n+23)/24;for(int i=a;i<=e;i+=st){int j=min(e,i+st-1),q=31-__builtin_clz(j-i+1);r=max(r,max(sp[q][i],sp[q][j-(1<<q)+1])+max(k*(gx[i]-x0),k*(gx[j]-x0)));}return r;}

// Prototype of the Lean checker: box = one cell of nodes per side, local dyadic coordinates (LB bits); multi-affine majorant, maximum over 8 vertices.
const int LB=12, LN=1<<LB; vector<vector<array<f,2>>> Mj; // Mj[i][heap index]: values at both ends of a line above the side function on the dyadic interval
D sv(int i,int a){D r=nd[i]+(nd[i+1]-nd[i])*a/LN;int k=min(ng-1,max(1,(int)(upper_bound(gx.begin(),gx.end(),r)-gx.begin())));D w=(r-gx[k-1])/(gx[k]-gx[k-1]);return gs[k-1]*(1-w)+gs[k]*w;}
void sides(){Mj.resize(m-1);
 #pragma omp parallel for schedule(dynamic) num_threads(8)
 for(int i=0;i<m-1;i++){vector<D> v(LN+1);for(int a=0;a<=LN;a++)v[a]=sv(i,a); // knots of S between grid points: raise neighbors
  int k0=upper_bound(gx.begin(),gx.end(),nd[i])-gx.begin();for(int k=k0;k<ng&&gx[k]<nd[i+1];k++){D x=(gx[k]-nd[i])/(nd[i+1]-nd[i])*LN;int a=min(LN-1,(int)x);D w=x-a,e=gs[k]-(v[a]*(1-w)+v[a+1]*w);if(e>0){v[a]+=e;v[a+1]+=e;}}
  Mj[i].resize(2*LN);for(int l=0;l<=LB;l++){int n=LN>>l;for(int j=0;j<(1<<l);j++){D A=v[j*n],B=v[j*n+n],e=0;for(int a=1;a<n;a++)e=max(e,v[j*n+a]-(A+(B-A)*a/n));Mj[i][(1<<l)+j]={(f)(A+e),(f)(B+e)};}}}}
struct Bx{int l[3],j[3];}; // interval j of level l
D MU=getenv("MU")?atof(getenv("MU")):.3,FL=getenv("FL")?atof(getenv("FL")):3;D WF=getenv("WF")?atof(getenv("WF")):.05; struct Tri{int c[3];};
bool lowok(D x0,D x1,D y0,D y1,D w1,int t){if(t>=NTH)return true;D k=cu[t],X=(x0+x1)/2,Y=(y0+y1)/2,hx=(x1-x0)/2,hy=(y1-y0)/2;return X*X+Y*Y-2*k*X*Y-2*fabs(X-k*Y)*hx-2*fabs(Y-k*X)*hy>=w1*w1;}
bool upok(D x0,D x1,D y0,D y1,D w0,int t){if(t<=0)return true;D k=cu[t];auto g=[&](D x,D y){return x*x+y*y-2*k*x*y;};return max(max(g(x0,y0),g(x0,y1)),max(g(x1,y0),g(x1,y1)))<=w0*w0;}
static D AC(D X,D Y,D w){return acos(max(-1.,min(1.,(X*X+Y*Y-w*w)/(2*X*Y))))/M_PI*NTH;}
bool empty_(const D(*e)[2]){return e[0][0]>e[1][1]+e[2][1]||e[1][0]>=e[0][1]||e[2][0]>=e[1][1];}
void ends(const Tri&T,const Bx&b,D(*e)[2]){for(int k=0;k<3;k++){D w=nd[T.c[k]+1]-nd[T.c[k]],h=w/(1<<b.l[k]);e[k][0]=nd[T.c[k]]+b.j[k]*h;e[k][1]=nd[T.c[k]]+(b.j[k]+1)*h;}}
D bnd(const Tri&T,const Bx&b){D e[3][2];ends(T,b,e);
  static const int P[3][3]={{0,1,2},{0,2,1},{1,2,0}}; // corner between sides P0, P1, opposite P2
  D V[3][2][4],qA[3][2],lam[3][2];
  for(int k=0;k<3;k++){int x=P[k][0],y=P[k][1],w=P[k][2];D x0=e[x][0],x1=e[x][1],y0=e[y][0],y1=e[y][1];
    D lo=1e9,hi=-1;for(D X:{x0,x1})for(D Y:{y0,y1}){lo=min(lo,AC(X,Y,e[w][0]));hi=max(hi,AC(X,Y,e[w][1]));}
    int t0=max(0,(int)lo),t1=min(NTH,(int)ceil(hi)),st=1;while(!upok(x0,x1,y0,y1,e[w][0],t0)){t0=max(0,t0-st);st*=2;}st=1;while(!lowok(x0,x1,y0,y1,e[w][1],t1)){t1=min(NTH,t1+st);st*=2;}if(t1<=t0){if(t1<NTH)t1=t0+1;else t0=t1-1;}
    int i=T.c[x],j=T.c[y];size_t N=NTH+1;const f*f00=&F[pid(i,j)*N],*f10=&F[pid(i+1,j)*N],*f01=&F[pid(i,j+1)*N],*f11=&F[pid(i+1,j+1)*N];
    f zz=zcell(cell[i],cell[j],x0,x1,y0,y1,zix[t0],zix[t1-1]);
    static thread_local vector<D> W[4];D s0=0,s1=0;
    for(int c=0;c<4;c++){D al=(b.j[x]+(c>>1))/(D)(1<<b.l[x]),be=(b.j[y]+(c&1))/(D)(1<<b.l[y]);D a0=(1-al)*(1-be),a1=al*(1-be),a2=(1-al)*be,a3=al*be;W[c].resize(t1-t0+1);D*w_=W[c].data();for(int t=t0;t<=t1;t++)w_[t-t0]=a0*f00[t]+a1*f10[t]+a2*f01[t]+a3*f11[t];s0+=w_[0];s1+=w_[t1-t0];}
    lam[k][0]=0;lam[k][1]=(s1-s0)/4/(cu[t1]-cu[t0])/(2*(x0+x1)*(y0+y1)/4);
    for(int md=0;md<2;md++)for(int c=0;c<4;c++){D z=2*lam[k][md]*e[x][c>>1]*e[y][c&1],r=-1e30;const D*w_=W[c].data();for(int t=t0;t<=t1;t++)r=max(r,w_[t-t0]-z*cu[t]);V[k][md][c]=r+fabs(z)*1.18e-6+zz+EPS;}}
  D sd[3][2];for(int k=0;k<3;k++){auto&q=Mj[T.c[k]][(1<<b.l[k])+b.j[k]];sd[k][0]=q[0];sd[k][1]=q[1];}
  D best=1e18;for(int c=0;c<8;c++){D q[3]={0,0,0};for(int k=0;k<3;k++){D l=lam[k][c>>k&1];q[P[k][0]]+=l;q[P[k][1]]+=l;q[P[k][2]]-=l;}
    D g[3][2];for(int k=0;k<3;k++){D a=e[k][0],B=e[k][1];if(q[k]>=0){g[k][0]=sd[k][0]+q[k]*a*a;g[k][1]=sd[k][1]+q[k]*B*B;}else{D h=(B-a)/2;g[k][0]=sd[k][0]+q[k]*(a*a-h*h);g[k][1]=sd[k][1]+q[k]*(B*B-h*h);}}
    D v[8];for(int d=0;d<8;d++){int o[3]={d>>2&1,d>>1&1,d&1};v[d]=c0+g[0][o[0]]+g[1][o[1]]+g[2][o[2]];for(int k=0;k<3;k++)v[d]+=V[k][c>>k&1][o[P[k][0]]*2+o[P[k][1]]];}
    D r=*max_element(v,v+8);
    if(r>target&&e[0][1]>e[1][0]+e[2][0]){ // multiplier for x <= y + z: least max over d of v + mu*s, s = y+z-x
      D s[8];for(int d=0;d<8;d++)s[d]=e[1][d>>1&1]+e[2][d&1]-e[0][d>>2&1];D lo=0,hi=1e18;for(int d=0;d<8;d++){if(v[d]<=target)continue;if(s[d]<0)lo=max(lo,(v[d]-target)/-s[d]);else lo=1e18;} if(lo<1e17){D r2=-1e18;for(int d=0;d<8;d++)r2=max(r2,v[d]+lo*s[d]);r=min(r,r2);}}
    best=min(best,r);if(best<=target)break;}
  return best;}

// thin: z <= CZ, x >= nd[1]; box = dyadic x, y, z and beta (angle between x and z) in grid steps [t0,t1]; alpha (between x and y) in [w0,w1]; gamma = n - beta - alpha
struct Tx{Bx b;int t0,t1;};
bool win(const D(*e)[2],const Tx&q,int&w0,int&w1,D&d0,D&d1,D&yl){D x0=e[0][0],x1=e[0][1],y0=e[1][0],y1=e[1][1],z0=e[2][0],z1=e[2][1];
  if(y1<z0||x1<y0)return false; yl=max(max(y0,x0-z1),x0/2); if(yl>y1)return false; D c0=cu[q.t0],c1=cu[q.t1]; // cos beta in [c1,c0]
  d1=z1*c0; D xl=max(x0,y0); D s2=1-c1*c1; d0=max(0.,min(z0*c1-z0*z0*s2/(2*max(xl-z0*c1,1e-12)),z1*c1-z1*z1*s2/(2*max(xl-z1*c1,1e-12)))); if(xl-z1<=0)d0=0;
  if(x1-y0<d0||x0-y1>d1)return false; if(q.t0>0&&lowok(x0,x1,z0,z1,y1,q.t0))return false; if(upok(x0,x1,z0,z1,y0,q.t1))return false;
  D s1=min(1.,z1*sin(q.t1*M_PI/NTH)/yl),s0=z0*sin(q.t0*M_PI/NTH)/y1; w1=min(NTH/2,(int)ceil(asin(s1)/M_PI*NTH)); w0=min(w1,(int)floor(asin(min(1.,s0))/M_PI*NTH)); if(w1==w0){if(w0)w0--;else w1++;} return true;}
f raise_(int i,int j,D x0,D x1,D y0,D y1,int t0,int t1){t0=max(0,t0);t1=min(NTH,max(t1,t0+1));return zcell(cell[i],cell[j],x0,x1,y0,y1,zix[t0],zix[t1-1]);}
D tbn(const Tri&T,const Tx&q){D e[3][2];ends(T,q.b,e);int w0,w1;D d0,d1,yl;if(!win(e,q,w0,w1,d0,d1,yl))return -1e9;const Bx&b=q.b;
  auto fr=[&](int s,int o){return (b.j[s]+o)/(D)(1<<b.l[s]);};size_t N=NTH+1;
  auto row=[&](int a,int c,int oa,int oc,int lo,int hi,vector<D>&W){D al=fr(a,oa),be=fr(c,oc);int i=T.c[a],j=T.c[c];const f*f00=&F[pid(i,j)*N],*f10=&F[pid(i+1,j)*N],*f01=&F[pid(i,j+1)*N],*f11=&F[pid(i+1,j+1)*N];D a0=(1-al)*(1-be),a1=al*(1-be),a2=(1-al)*be,a3=al*be;W.resize(hi-lo+1);for(int t=lo;t<=hi;t++)W[t-lo]=a0*f00[t]+a1*f10[t]+a2*f01[t]+a3*f11[t];};
  int s0=max(0,NTH-q.t1-w1),s1=NTH-q.t0-w0; static thread_local vector<D> A[4],B[4],C; D Vxy[4];
  for(int c=0;c<4;c++){row(0,2,c>>1,c&1,q.t0,q.t1,A[c]);row(1,2,c>>1,c&1,s0,s1,B[c]);row(0,1,c>>1,c&1,w0,w1,C);Vxy[c]=*max_element(C.begin(),C.end());}
  D z=raise_(T.c[0],T.c[1],e[0][0],e[0][1],e[1][0],e[1][1],w0,w1)+raise_(T.c[0],T.c[2],e[0][0],e[0][1],e[2][0],e[2][1],q.t0,q.t1)+raise_(T.c[1],T.c[2],e[1][0],e[1][1],e[2][0],e[2][1],s0,s1);
  // window maxima of B
  int nt=q.t1-q.t0+1; static thread_local vector<D> BM[4]; for(int c=0;c<4;c++){BM[c].assign(nt,-1e30);for(int t=0;t<nt;t++){int g=NTH-q.t0-t;for(int w=w0;w<=w1;w++){int s=g-w;if(s>=s0&&s<=s1)BM[c][t]=max(BM[c][t],B[c][s-s0]);}}}
  D sd[3][2];for(int k=0;k<3;k++){auto&p=Mj[T.c[k]][(1<<b.l[k])+b.j[k]];sd[k][0]=p[0];sd[k][1]=p[1];}
  D v[8],r=-1e18;for(int d=0;d<8;d++){int x=d>>2&1,y=d>>1&1,o=d&1;D M=-1e30;auto&a=A[x*2+o];auto&bb=BM[y*2+o];for(int t=0;t<nt;t++)M=max(M,a[t]+bb[t]);v[d]=c0+3*EPS+z+sd[0][x]+sd[1][y]+sd[2][o]+Vxy[x*2+y]+M;r=max(r,v[d]);}
  if(r>target){ // multiplier for d0 <= x-y <= d1
    for(int sg=0;sg<2;sg++){D s[8];for(int d=0;d<8;d++){D dd=e[0][d>>2&1]-e[1][d>>1&1];s[d]=sg?dd-d0:d1-dd;}D lo=0;bool ok=1;for(int d=0;d<8;d++)if(v[d]>target){if(s[d]<0)lo=max(lo,(v[d]-target)/-s[d]);else ok=0;}if(!ok)continue;D r2=-1e18;for(int d=0;d<8;d++)r2=max(r2,v[d]+lo*s[d]);r=min(r,r2);}}
  return r;}
int main(int c,char**v){double CZ=atof(getenv("CZ")?getenv("CZ"):".1");FILE*fp=fopen(v[1],"rb");int hd[4];auto rd=[&](void*p,size_t s,size_t n){if(fread(p,s,n,fp)!=n){puts("read");exit(1);}};rd(hd,4,4);m=hd[0];NTH=hd[1];BS=hd[2];ZB=hd[3];target=atof(v[2]);D secs=atof(v[3]);int th=atoi(v[4]);int FR=c>5?atoi(v[5]):1;
  nd.resize(m);cell.resize(m);rd(nd.data(),8,m);rd(cell.data(),4,m);zix.resize(NTH);rd(zix.data(),4,NTH);size_t np=(size_t)m*(m+1)/2;for(int t=0;t<=NTH;t++)cu.push_back(cos(t*M_PI/NTH));F.resize(np*(NTH+1));rd(F.data(),4,F.size());Z.resize((size_t)BS*BS*ZB);rd(Z.data(),4,Z.size());rd(&ng,4,1);gx.resize(ng);gs.resize(ng);rd(gx.data(),8,ng);rd(gs.data(),8,ng);rd(&c0,8,1);readsplit(fp);fclose(fp);

 {vector<f> G2;size_t N=NTH+1;size_t M2=(size_t)(m+1)*(m+2)/2;G2.resize(M2*N);
  #pragma omp parallel for num_threads(8) schedule(dynamic)
  for(int i=0;i<=m;i++)for(int j=0;j<=i;j++)memcpy(&G2[pid(i,j)*N],&F[pid(max(0,i-1),max(0,j-1))*N],4*N);F.swap(G2);nd.insert(nd.begin(),0);cell.insert(cell.begin(),0);m++;gx.insert(gx.begin(),0);gs.insert(gs.begin(),gs[0]);ng++;}
 sides();double t0=omp_get_wtime(),te=t0+secs;atomic<long> lf{0},ev{0},fl{0},rt{0},r1{0};atomic<int> nx{0};int dep=0;vector<array<D,4>> bad;

 map<int,array<long,3>> cat; vector<pair<D,array<D,8>>> bd; int PB=getenv("PB")?atoi(getenv("PB")):32;
 #pragma omp parallel num_threads(th)
 {long l_=0,e_=0,f_=0,r_=0;int dm=0;map<int,array<long,3>> lc;for(;;){int i=nx++;if(i>=m-1)break;if(i<1)continue;for(int j=0;j<=i;j++)for(int k=0;k<=j&&nd[k]<CZ-1e-9;k++){if(nd[i]>=nd[j+1]+nd[k+1])continue;Tri T{{i,j,k}};for(int t0=0;t0<NTH/2;t0+=PB){if(omp_get_wtime()>te)break;r_++;long ff=0,l0=l_;D wB=-1e9;Tx wq{};
   auto rec=[&](auto&&S,Tx q,D B,int d)->void{if(ff>20)return;if(B<=target){l_++;return;}dm=max(dm,d);if(d>=36){ff++;if(B>wB){wB=B;wq=q;}return;}D bs=1e18;Tx p1,p2;D b1=0,b2=0;int bk=-1;D E[3][2];ends(T,q.b,E);D wm=0;for(int s=0;s<3;s++)wm=max(wm,E[s][1]-E[s][0]);
     for(int s=0;s<4;s++){Tx a=q,c=q;if(s<3){if(q.b.l[s]>=LB||E[s][1]-E[s][0]<WF*wm)continue;a.b.l[s]++;c.b.l[s]++;a.b.j[s]*=2;c.b.j[s]=a.b.j[s]+1;}else{if(q.t1-q.t0<2)continue;a.t1=c.t0=(q.t0+q.t1)/2;}
       D u=tbn(T,a),x=tbn(T,c);e_+=2;D z=max(u,x)+MU*max(min(u,x),target-FL);if(z<bs){bs=z;bk=s;p1=a;p2=c;b1=u;b2=x;}}
     if(bk<0){ff++;if(B>wB){wB=B;wq=q;}return;}S(S,p1,b1,d+1);S(S,p2,b2,d+1);};
   Tx q{{{0,0,0},{0,0,0}},t0,t0+PB};e_++;rec(rec,q,tbn(T,q),0);f_+=ff;if(l_-l0>200000)
#pragma omp critical
 printf("big %ld ff %ld: %g-%g %g-%g %g-%g t %d\n",l_-l0,ff,nd[i],nd[i+1],nd[j],nd[j+1],nd[k],nd[k+1],t0);
auto&A=lc[k];A[0]+=l_-l0;A[1]+=ff;A[2]++;if(ff){D E[3][2];ends(T,wq.b,E);
    #pragma omp critical
    bd.push_back({wB,{E[0][0],E[0][1],E[1][0],E[1][1],E[2][0],E[2][1],(D)wq.t0,(D)wq.t1}});}}}}
  lf+=l_;ev+=e_;fl+=f_;rt+=r_;
  #pragma omp critical
  {dep=max(dep,dm);for(auto&[k,a]:lc)for(int j=0;j<3;j++)cat[k][j]+=a[j];}}
 printf("thin target %g: %ld roots, leaves %ld, evals %ld, unresolved %ld, depth %d, %.0fs%s\n",target,(long)rt,(long)lf,(long)ev,(long)fl,dep,omp_get_wtime()-t0,omp_get_wtime()>te?" TIME UP":"");
 for(auto&[k,a]:cat)printf(" z in %g..%g: roots %ld leaves %ld unresolved %ld\n",nd[k],nd[k+1],a[2],a[0],a[1]);sort(bd.begin(),bd.end(),[](auto&a,auto&b){return a.first>b.first;});for(size_t i=0;i<min<size_t>(8,bd.size());i++){auto&a=bd[i].second;printf("  %.3f x %.7f %.7f y %.7f %.7f z %.7f %.7f t %g %g\n",bd[i].first,a[0],a[1],a[2],a[3],a[4],a[5],a[6],a[7]);}}
