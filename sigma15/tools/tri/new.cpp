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
struct Box{D a[3],b[3];}; // a>=b>=c
static inline D cv(D x,D y,D w){return (x*x+y*y-w*w)/(2*x*y);}
int nodesin(D lo,D hi,int&i0,int&i1){i0=max(0,min(m-2,(int)(upper_bound(nd.begin(),nd.end(),lo)-nd.begin())-1));i1=max(i0+1,min(m-1,(int)(lower_bound(nd.begin(),nd.end(),hi)-nd.begin())));return i1-i0;}
bool tight(Box&q){for(int it=0;it<3;it++){q.b[0]=min(q.b[0],q.b[1]+q.b[2]);q.a[1]=max(q.a[1],q.a[0]-q.b[2]);q.a[2]=max(q.a[2],q.a[0]-q.b[1]);q.b[1]=min(q.b[1],q.b[0]);q.b[2]=min(q.b[2],q.b[1]);q.a[1]=max(q.a[1],q.a[2]);q.a[0]=max(q.a[0],q.a[1]);}
  if(q.b[2]<=CT&&q.a[0]>=RT*q.b[2])return false; for(int k=0;k<3;k++){if(q.a[k]>q.b[k]+1e-13)return false;q.b[k]=max(q.b[k],q.a[k]);}return true;}

// NEW BOUND: identities L (x^2+y^2-w^2-2xy cos t)=0 instead of Taylor expansion. All steps provable.
static long nev=0;
// range of the angle in grid steps, by the convex form f = x^2+y^2-2 k x y
bool lowok(D x0,D x1,D y0,D y1,D w1,int t){ if(t>=NTH)return true; D k=cu[t],X=(x0+x1)/2,Y=(y0+y1)/2,hx=(x1-x0)/2,hy=(y1-y0)/2; return X*X+Y*Y-2*k*X*Y-2*fabs(X-k*Y)*hx-2*fabs(Y-k*X)*hy>=w1*w1; } // angle <= t everywhere
bool upok(D x0,D x1,D y0,D y1,D w0,int t){ if(t<=0)return true; D k=cu[t]; auto f=[&](D x,D y){return x*x+y*y-2*k*x*y;}; return max(max(f(x0,y0),f(x0,y1)),max(f(x1,y0),f(x1,y1)))<=w0*w0; }
D bound(const Box&q){
  int I0[3],I1[3];D mid[3],h[3];for(int k=0;k<3;k++){if(nodesin(q.a[k],q.b[k],I0[k],I1[k])>MC)return 1e9;mid[k]=(q.a[k]+q.b[k])/2;h[k]=(q.b[k]-q.a[k])/2;}
  D C[3][2],sl[3][2][3],La[3][2]; bool m1[3];
  static thread_local vector<D> W,V;
  for(int k=0;k<3;k++){int x=(k+1)%3,y=(k+2)%3; D x0=q.a[x],x1=q.b[x],y0=q.a[y],y1=q.b[y];
    // guess, then step until the tests hold
    auto ac=[&](D X,D Y,D w){return acos(max(-1.,min(1.,cv(X,Y,w))))/M_PI*NTH;};
    D lo=1e9,hi=-1;for(D X:{x0,x1})for(D Y:{y0,y1}){lo=min(lo,ac(X,Y,q.a[k]));hi=max(hi,ac(X,Y,q.b[k]));}
    int t0=max(0,(int)floor(lo)),t1=min(NTH,(int)ceil(hi)); int st=1; while(!upok(x0,x1,y0,y1,q.a[k],t0)){t0=max(0,t0-st);st*=2;} st=1; while(!lowok(x0,x1,y0,y1,q.b[k],t1)){t1=min(NTH,t1+st);st*=2;} if(t1<=t0){if(t1<NTH)t1=t0+1;else t0=t1-1;}
    int cx0=cell[I0[x]],cx1=cell[I1[x]-1],cy0=cell[I0[y]],cy1=cell[I1[y]-1],z0=zix[min(t0,NTH-1)],z1=max(z0,zix[min(NTH-1,max(0,t1-1))]);f zz=0;for(int i=cx0;i<=cx1;i++)for(int j=cy0;j<=cy1;j++)zz=max(zz,zcell(i,j,x0,x1,y0,y1,z0,z1));
    D px[64],py[64];int np=0,mp=0;px[np++]=x0;for(int i=I0[x]+1;i<I1[x];i++)if(nd[i]>x0&&nd[i]<x1)px[np++]=nd[i];px[np++]=x1;py[mp++]=y0;for(int i=I0[y]+1;i<I1[y];i++)if(nd[i]>y0&&nd[i]<y1)py[mp++]=nd[i];py[mp++]=y1;
    int n=t1-t0+1; W.assign((size_t)np*mp*n,0);
    auto wt=[&](int s,D r,int&i){i=I0[s];while(i<I1[s]-1&&nd[i+1]<=r)i++;return max(0.,min(1.,(r-nd[i])/(nd[i+1]-nd[i])));};
    for(int i=0;i<np;i++)for(int j=0;j<mp;j++){int a,b;D al=wt(x,px[i],a),be=wt(y,py[j],b);D*w=&W[((size_t)i*mp+j)*n]; const f*f00=&F[pid(a,b)*(NTH+1)],*f10=&F[pid(a+1,b)*(NTH+1)],*f01=&F[pid(a,b+1)*(NTH+1)],*f11=&F[pid(a+1,b+1)*(NTH+1)];
      for(int t=0;t<n;t++)w[t]=(1-al)*(1-be)*f00[t0+t]+al*(1-be)*f10[t0+t]+(1-al)*be*f01[t0+t]+al*be*f11[t0+t];}
    m1[k]=true; D uc=max(-1.,min(1.,cv(mid[x],mid[y],mid[k])));
    for(int md=0;md<2;md++){ D la=0; if(md){ // slope in cos t of the mean of the corners, between the ends of the range (at least one step around)
        D s0=0,s1=0;for(D*w:{&W[0],&W[(size_t)(mp-1)*n],&W[((size_t)(np-1)*mp)*n],&W[((size_t)np*mp-1)*n]}){s0+=w[0]/4;s1+=w[n-1]/4;} la=(s1-s0)/(cu[t1]-cu[t0])/(2*mid[x]*mid[y]);}
      V.assign(np*mp,0);for(int i=0;i<np;i++)for(int j=0;j<mp;j++){D c=2*la*px[i]*py[j],z=-1e30;const D*w=&W[((size_t)i*mp+j)*n];for(int t=0;t<n;t++)z=max(z,w[t]-c*cu[t0+t]);V[i*mp+j]=z+fabs(c)*1.18e-6;}
      D v00=V[0],v01=V[mp-1],v10=V[(np-1)*mp],v11=V[np*mp-1],sx=h[x]>0?(v10+v11-v00-v01)/(4*h[x]):0,sy=h[y]>0?(v01+v11-v00-v10)/(4*h[y]):0,c=-1e18;
      for(int i=0;i<np;i++)for(int j=0;j<mp;j++)c=max(c,V[i*mp+j]-sx*(px[i]-mid[x])-sy*(py[j]-mid[y]));
      sl[k][md][x]=sx;sl[k][md][y]=sy;sl[k][md][k]=0;C[k][md]=c+zz+EPS;La[k][md]=la;}
    }
  D best=1e18; bool deg=q.b[0]>q.a[1]+q.a[2];
  for(int c=0;c<8;c++){D cs=c0,s[3]={0,0,0},qd[3]={0,0,0};for(int k=0;k<3;k++){int md=c>>k&1;cs+=C[k][md];for(int j=0;j<3;j++)s[j]+=sl[k][md][j];D l=La[k][md];qd[k]-=l;qd[(k+1)%3]+=l;qd[(k+2)%3]+=l;}
    // qd r^2 <= qd (2 m r - m^2) + max(qd,0) h^2
    for(int j=0;j<3;j++){cs+=qd[j]*mid[j]*mid[j]+max(qd[j],0.)*h[j]*h[j];s[j]+=2*qd[j]*mid[j];}
    auto ev=[&](D l){return cs+l*(mid[1]+mid[2]-mid[0])+sidemax(q.a[0],q.b[0],mid[0],s[0]-l)+sidemax(q.a[1],q.b[1],mid[1],s[1]+l)+sidemax(q.a[2],q.b[2],mid[2],s[2]+l);};
    D v=ev(0);if(deg&&v>target&&v<target+20){D lo=0,hi=1;D w=ev(hi),pv=v;while(w<pv&&hi<1e6){pv=w;hi*=4;w=ev(hi);}for(int it=0;it<12;it++){D a=lo+(hi-lo)/3,b=hi-(hi-lo)/3;D A=ev(a),B=ev(b);v=min(v,min(A,B));if(v<=target)break;if(A<B)hi=b;else lo=a;}}
    best=min(best,v);if(best<=target)break;}
  return best;}
D cut(D lo,D hi){if(hi>2.5*lo)return sqrt(lo*hi);D c=(lo+hi)/2;int i=lower_bound(nd.begin(),nd.end(),c)-nd.begin();D b=c,bd=.2*(hi-lo);for(int j=max(0,i-1);j<=min(m-1,i);j++)if(fabs(nd[j]-c)<bd){bd=fabs(nd[j]-c);b=nd[j];}return b;}
#ifndef NOMAIN
int main(int c,char**v){if(getenv("CT"))CT=atof(getenv("CT"));if(getenv("RT"))RT=atof(getenv("RT"));FILE*fp=fopen(v[1],"rb");int hd[4];auto rd=[&](void*p,size_t s,size_t n){if(fread(p,s,n,fp)!=n){puts("read");exit(1);}};rd(hd,4,4);m=hd[0];NTH=hd[1];BS=hd[2];ZB=hd[3];target=atof(v[2]);D secs=atof(v[3]);int th=atoi(v[4]);if(c>5)MC=atoi(v[5]);
  nd.resize(m);cell.resize(m);rd(nd.data(),8,m);rd(cell.data(),4,m);zix.resize(NTH);rd(zix.data(),4,NTH);size_t np=(size_t)m*(m+1)/2;for(int t=0;t<=NTH;t++)cu.push_back(cos(t*M_PI/NTH));F.resize(np*(NTH+1));rd(F.data(),4,F.size());Z.resize((size_t)BS*BS*ZB);rd(Z.data(),4,Z.size());rd(&ng,4,1);gx.resize(ng);gs.resize(ng);rd(gx.data(),8,ng);rd(gs.data(),8,ng);rd(&c0,8,1);readsplit(fp);fclose(fp);
  auto blk=[&](vector<f>&t,vector<f>&b){b.resize(np*(NTH/BL));
    #pragma omp parallel for num_threads(8)
    for(size_t p=0;p<np;p++)for(int k=0;k<NTH/BL;k++)b[p*(NTH/BL)+k]=*max_element(&t[p*(NTH+1)+k*BL],&t[p*(NTH+1)+k*BL]+BL);};blk(F,Fb);
  sp.push_back(gs);for(int k=1;(1<<k)<=ng;k++){vector<D> q(ng-(1<<k)+1);for(size_t i=0;i<q.size();i++)q[i]=max(sp[k-1][i],sp[k-1][i+(1<<(k-1))]);sp.push_back(q);}
  if(c>6){D x[6];while(scanf("%lf %lf %lf %lf %lf %lf",x,x+1,x+2,x+3,x+4,x+5)==6){Box q{{x[0],x[2],x[4]},{x[1],x[3],x[5]}};printf("%.6f\n",bound(q));}return 0;}
  auto split=[&](const Box&q,int k,Box&a,Box&b){a=b=q;D z=cut(q.a[k],q.b[k]);a.b[k]=z;b.a[k]=z;}; D t0=omp_get_wtime();
  vector<Box> Q{{{.001,.001,.001},{56,56,56}}},R; long pre=0;
  while(Q.size()<150000&&Q.size()){vector<vector<Box>> o(th);vector<long> pl(th);
    #pragma omp parallel for num_threads(th) schedule(dynamic,64)
    for(size_t i=0;i<Q.size();i++){Box q=Q[i];if(!tight(q))continue;int t=omp_get_thread_num();if(bound(q)<=target){pl[t]++;continue;}int k=0;D w=-1;for(int j=0;j<3;j++){int a,b;int n=nodesin(q.a[j],q.b[j],a,b);D z=q.b[j]-q.a[j]<1e-9?0:(n>MC?1000+n:0)+log(q.b[j]/q.a[j])+.3*(q.b[j]-q.a[j]);if(z>w){w=z;k=j;}}Box a,b;split(q,k,a,b);o[t].push_back(a);o[t].push_back(b);}
    Q.clear();for(auto&a:o)Q.insert(Q.end(),a.begin(),a.end());for(long x:pl)pre+=x;}
  mt19937 rg(1);shuffle(Q.begin(),Q.end(),rg);printf("%zu subtrees, %ld leaves before, %.0fs\n",Q.size(),pre,omp_get_wtime()-t0);fflush(stdout);
  atomic<size_t> nx{0};atomic<long> leaves{0},evals{0},fails{0},done{0},empt{0};map<int,array<D,3>> cat;vector<pair<long,Box>> big;D te=omp_get_wtime()+secs;const long CAP=400000;
  #pragma omp parallel num_threads(th)
  {map<int,array<D,3>> lc;vector<pair<long,Box>> lb;while(omp_get_wtime()<te){size_t i=nx++;if(i>=Q.size())break;long lf=0,ev=0,fl=0;D wf=-1e9;Box fb{};vector<array<D,3>> du;auto dm=[&](const Box&q){if(du.size()<50)du.push_back({(q.a[0]+q.b[0])/2,(q.a[1]+q.b[1])/2,(q.a[2]+q.b[2])/2});};
    auto rec=[&](auto&&self,Box q,D B,int d)->void{if(lf+fl>CAP||fl>FCAP)return;if(B<=target){lf++;return;}if(d>70){fl++;dm(q);if(B>wf&&B<1e8){wf=B;fb=q;}return;}
      D bs=1e18;Box p1,p2;D b1=0,b2=0;bool h1=0,h2=0;D wm=0;for(int k=0;k<3;k++)wm=max(wm,q.b[k]-q.a[k]);
      for(int k=0;k<3;k++){D w=q.b[k]-q.a[k];if(w<1e-8||w<.05*wm)continue;Box a,b;split(q,k,a,b);bool ha=tight(a),hb=tight(b);D u=ha?bound(a):-1e9,x=hb?bound(b):-1e9;ev+=2;D z=max(u,x);if(z<1e8)z+=.3*max(min(u,x),target-3);else{int i,j;z=1e12-nodesin(q.a[k],q.b[k],i,j)*1e9;}if(z<bs){bs=z;p1=a;p2=b;b1=u;b2=x;h1=ha;h2=hb;}}
      if(bs>=1e18){fl++;dm(q);if(B>wf&&B<1e8){wf=B;fb=q;}return;}if(h1)self(self,p1,b1,d+1);if(h2)self(self,p2,b2,d+1);};
    Box q=Q[i];if(tight(q))rec(rec,q,bound(q),0);leaves+=lf;evals+=ev;fails+=fl;done++;D z=q.a[2];int k=z<.01?0:z<.05?1:z<.3?2:z<1?3:z<1.9?4:z<2.1?5:z<4.2?6:z<10?7:8;auto&A=lc[k];A[0]+=lf;A[1]+=fl;A[2]++;if(fl)lb.push_back({fl,fb});if(lf+fl>CAP)lb.push_back({-lf,q});if(du.size())
   #pragma omp critical
   DU.insert(DU.end(),du.begin(),du.end());}
   #pragma omp critical
   {for(auto&[k,a]:lc)for(int j=0;j<3;j++)cat[k][j]+=a[j];big.insert(big.end(),lb.begin(),lb.end());}}
  D fr=(D)done/Q.size();printf("target %g: subtrees done %ld (%.2f%%), leaves %ld, unresolved %ld, evaluations %ld, %.0fs => estimate %.3g leaves in all, %.3g unresolved\n",target,(long)done,100*fr,(long)leaves,(long)fails,(long)evals,omp_get_wtime()-t0,pre+leaves/fr,fails/fr);
  const char*nm[]={"<.01","<.05","<.3","<1","<1.9","~2","<4.2","<10",">10"};for(auto&[k,a]:cat)printf("  smallest side %-5s subtrees %.0f leaves %.0f (est %.3g) unresolved %.0f\n",nm[k],a[2],a[0],a[0]/fr,a[1]);
  sort(big.begin(),big.end(),[](auto&a,auto&b){return labs(a.first)>labs(b.first);});for(size_t i=0;i<min<size_t>(8,big.size());i++){auto&q=big[i].second;printf("  %s %ld [%.6f,%.6f][%.6f,%.6f][%.6f,%.6f] bound %.3f\n",big[i].first<0?"capped":"unresolved",labs(big[i].first),q.a[0],q.b[0],q.a[1],q.b[1],q.a[2],q.b[2],bound(q));} dump();}
#endif
