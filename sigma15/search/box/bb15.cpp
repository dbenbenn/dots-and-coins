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
int m,NTH,BS,ZB,ng,MC=8; vector<D> nd,gx,gs; vector<int> cell,zix; vector<f> F,G,H,Fb,Hb,Z; vector<vector<D>> sp; vector<D> cg; D c0,target; const int BL=16; D CT=0,RT=4;
inline size_t pid(int i,int j){if(i<j)swap(i,j);return (size_t)i*(i+1)/2+j;}
static f rmax(const f*t,const f*b,int a,int e){f r=-1e30f;while(a<=e&&a%BL)r=max(r,t[a++]);while(a+BL-1<=e){r=max(r,b[a/BL]);a+=BL;}while(a<=e)r=max(r,t[a++]);return r;}
D sidemax(D lo,D hi,D x0,D k){ // max of S(x)+k(x-x0)
  int a=upper_bound(gx.begin(),gx.end(),lo)-gx.begin(),e=lower_bound(gx.begin(),gx.end(),hi)-gx.begin()-1; auto at=[&](int i,D x){i=max(1,min(i,ng-1));D w=(x-gx[i-1])/(gx[i]-gx[i-1]);return gs[i-1]*(1-w)+gs[i]*w+k*(x-x0);};
  D r=max(at(a,lo),at(e+1,hi)); if(a>e)return r; int n=e-a+1; if(n<=48){for(int i=a;i<=e;i++)r=max(r,gs[i]+k*(gx[i]-x0));return r;}
  int st=(n+23)/24;for(int i=a;i<=e;i+=st){int j=min(e,i+st-1),q=31-__builtin_clz(j-i+1);r=max(r,max(sp[q][i],sp[q][j-(1<<q)+1])+max(k*(gx[i]-x0),k*(gx[j]-x0)));}return r;}
struct Box{D a[3],b[3];}; // a>=b>=c
static inline D cv(D x,D y,D w){return (x*x+y*y-w*w)/(2*x*y);}
int nodesin(D lo,D hi,int&i0,int&i1){i0=max(0,min(m-2,(int)(upper_bound(nd.begin(),nd.end(),lo)-nd.begin())-1));i1=max(i0+1,min(m-1,(int)(lower_bound(nd.begin(),nd.end(),hi)-nd.begin())));return i1-i0;}
bool tight(Box&q){for(int it=0;it<3;it++){q.b[0]=min(q.b[0],q.b[1]+q.b[2]);q.a[1]=max(q.a[1],q.a[0]-q.b[2]);q.a[2]=max(q.a[2],q.a[0]-q.b[1]);q.b[1]=min(q.b[1],q.b[0]);q.b[2]=min(q.b[2],q.b[1]);q.a[1]=max(q.a[1],q.a[2]);q.a[0]=max(q.a[0],q.a[1]);}
  if(q.b[2]<=CT&&q.a[0]>=RT*q.b[2])return false; for(int k=0;k<3;k++){if(q.a[k]>q.b[k]+1e-13)return false;q.b[k]=max(q.b[k],q.a[k]);}return true;}
D bound(const Box&q){ // 1e9: too many cells
  int I0[3],I1[3];D mid[3],h[3];for(int k=0;k<3;k++){if(nodesin(q.a[k],q.b[k],I0[k],I1[k])>MC)return 1e9;mid[k]=(q.a[k]+q.b[k])/2;h[k]=(q.b[k]-q.a[k])/2;}
  D C[3][2],sl[3][2][3]; bool m1[3]; static thread_local vector<D> U,V;
  for(int k=0;k<3;k++){int x=(k+1)%3,y=(k+2)%3;D xs[2]={q.a[x],q.b[x]},ys[2]={q.a[y],q.b[y]},c1=1,c2=-1;
    for(D X:xs)for(D Y:ys){c2=max(c2,cv(X,Y,q.a[k]));c1=min(c1,cv(X,Y,q.b[k]));}
    D w=q.b[k];for(D Y:ys)if(Y>w){D X=sqrt(Y*Y-w*w);if(X>xs[0]&&X<xs[1])c1=min(c1,cv(X,Y,w));}for(D X:xs)if(X>w){D Y=sqrt(X*X-w*w);if(Y>ys[0]&&Y<ys[1])c1=min(c1,cv(X,Y,w));}
    D raw1=c1,raw2=c2;c1=max(-1.,min(1.,c1));c2=max(-1.,min(1.,c2));int t0=max(0,(int)floor(acos(c2)/M_PI*NTH)),t1=min(NTH,(int)ceil(acos(c1)/M_PI*NTH));
    int cx0=cell[I0[x]],cx1=cell[I1[x]-1],cy0=cell[I0[y]],cy1=cell[I1[y]-1],z0=zix[min(t0,NTH-1)],z1=max(z0,zix[min(NTH-1,max(0,t1-1))]);f zz=0;for(int i=cx0;i<=cx1;i++)for(int j=cy0;j<=cy1;j++){const f*p=&Z[((size_t)i*BS+j)*ZB];for(int t=z0;t<=z1;t++)zz=max(zz,p[t]);}
    int nx=I1[x]-I0[x]+1,ny=I1[y]-I0[y]+1;U.resize(nx*ny);D uc=cv(mid[x],mid[y],mid[k]);int g=min(NTH,max(0,(int)lround(acos(max(-1.,min(1.,uc)))/M_PI*NTH)));D ug=cos(g*M_PI/NTH),al=c1-ug,be=c2-ug,R=max(fabs(al),fabs(be));
    auto wt=[&](int s,D r,int&i){i=I0[s];while(i<I1[s]-1&&nd[i+1]<=r)i++;return max(0.,min(1.,(r-nd[i])/(nd[i+1]-nd[i])));};
    m1[k]=R<.7;
    for(int md=0;md<2;md++){if(md&&!m1[k])break;D Du=0; if(md){int i,j;D a=wt(x,mid[x],i),b=wt(y,mid[y],j);auto gg=[&](int i,int j){return (D)G[pid(i,j)*(NTH+1)+g];};Du=(1-a)*(1-b)*gg(i,j)+a*(1-b)*gg(i+1,j)+(1-a)*b*gg(i,j+1)+a*b*gg(i+1,j+1);}
      for(int i=0;i<nx;i++)for(int j=0;j<ny;j++){size_t p=pid(I0[x]+i,I0[y]+j);if(!md)U[i*ny+j]=rmax(&F[p*(NTH+1)],&Fb[p*(NTH/BL)],t0,t1);else{D gd=G[p*(NTH+1)+g]-Du;U[i*ny+j]=F[p*(NTH+1)+g]+max(gd*al,gd*be)+.5*max(0.f,rmax(&H[p*(NTH+1)],&Hb[p*(NTH/BL)],min(t0,g),max(t1,g)))*R*R;}}
      // values at the ends of the box and the nodes inside
      D px[64],py[64];int np=0,mp=0;px[np++]=q.a[x];for(int i=I0[x]+1;i<I1[x];i++)if(nd[i]>q.a[x]&&nd[i]<q.b[x])px[np++]=nd[i];px[np++]=q.b[x];py[mp++]=q.a[y];for(int i=I0[y]+1;i<I1[y];i++)if(nd[i]>q.a[y]&&nd[i]<q.b[y])py[mp++]=nd[i];py[mp++]=q.b[y];
      V.resize(np*mp);D ax[64],ay[64];int ix[64],iy[64];for(int i=0;i<np;i++)ax[i]=wt(x,px[i],ix[i]);for(int j=0;j<mp;j++)ay[j]=wt(y,py[j],iy[j]);
      for(int i=0;i<np;i++)for(int j=0;j<mp;j++){int a=ix[i]-I0[x],b=iy[j]-I0[y];V[i*mp+j]=(1-ax[i])*(1-ay[j])*U[a*ny+b]+ax[i]*(1-ay[j])*U[(a+1)*ny+b]+(1-ax[i])*ay[j]*U[a*ny+b+1]+ax[i]*ay[j]*U[(a+1)*ny+b+1];}
      D v00=V[0],v01=V[mp-1],v10=V[(np-1)*mp],v11=V[np*mp-1],sx=h[x]>0?(v10+v11-v00-v01)/(4*h[x]):0,sy=h[y]>0?(v01+v11-v00-v10)/(4*h[y]):0,c=-1e18;
      for(int i=0;i<np;i++)for(int j=0;j<mp;j++)c=max(c,V[i*mp+j]-sx*(px[i]-mid[x])-sy*(py[j]-mid[y]));
      sl[k][md][x]=sx;sl[k][md][y]=sy;sl[k][md][k]=0;
      if(md){D X=mid[x],Y=mid[y],W=mid[k],gx_=1/Y-uc/X,gy_=1/X-uc/Y,gw=-W/(X*Y),n1=0,n2=0;for(int e=0;e<27;e++){D dx=(e%3-1)*h[x],dy=(e/3%3-1)*h[y],dw=(e/9-1)*h[k];D z=cv(X+dx,Y+dy,W+dw)-uc-gx_*dx-gy_*dy-gw*dw;n1=min(n1,z);n2=max(n2,z);}
        c+=Du*(uc-ug)+max(Du*n1,Du*n2)*1.1;sl[k][1][x]+=Du*gx_;sl[k][1][y]+=Du*gy_;sl[k][1][k]+=Du*gw;}
      C[k][md]=c+zz;}
    }
  D best=1e18; bool deg=q.b[0]>q.a[1]+q.a[2];
  for(int c=0;c<8;c++){bool ok=true;D cs=c0,s[3]={0,0,0};for(int k=0;k<3;k++){int md=c>>k&1;if(md&&!m1[k])ok=false;}if(!ok)continue;for(int k=0;k<3;k++){int md=c>>k&1;cs+=C[k][md];for(int j=0;j<3;j++)s[j]+=sl[k][md][j];}
    auto ev=[&](D l){return cs+l*(mid[1]+mid[2]-mid[0])+sidemax(q.a[0],q.b[0],mid[0],s[0]-l)+sidemax(q.a[1],q.b[1],mid[1],s[1]+l)+sidemax(q.a[2],q.b[2],mid[2],s[2]+l);};
    D v=ev(0);if(deg&&v>target&&v<target+20){D lo=0,hi=1;D w=ev(hi),pv=v;while(w<pv&&hi<1e6){pv=w;hi*=4;w=ev(hi);}for(int it=0;it<12;it++){D a=lo+(hi-lo)/3,b=hi-(hi-lo)/3;D A=ev(a),B=ev(b);v=min(v,min(A,B));if(v<=target)break;if(A<B)hi=b;else lo=a;}}
    best=min(best,v);if(best<=target)break;}
  return best;}
D cut(D lo,D hi){if(hi>2.5*lo)return sqrt(lo*hi);D c=(lo+hi)/2;int i=lower_bound(nd.begin(),nd.end(),c)-nd.begin();D b=c,bd=.2*(hi-lo);for(int j=max(0,i-1);j<=min(m-1,i);j++)if(fabs(nd[j]-c)<bd){bd=fabs(nd[j]-c);b=nd[j];}return b;}
#ifndef NOMAIN
int main(int c,char**v){if(getenv("CT"))CT=atof(getenv("CT"));if(getenv("RT"))RT=atof(getenv("RT"));FILE*fp=fopen(v[1],"rb");int hd[4];auto rd=[&](void*p,size_t s,size_t n){if(fread(p,s,n,fp)!=n){puts("read");exit(1);}};rd(hd,4,4);m=hd[0];NTH=hd[1];BS=hd[2];ZB=hd[3];target=atof(v[2]);D secs=atof(v[3]);int th=atoi(v[4]);if(c>5)MC=atoi(v[5]);
  nd.resize(m);cell.resize(m);rd(nd.data(),8,m);rd(cell.data(),4,m);zix.resize(NTH);rd(zix.data(),4,NTH);size_t np=(size_t)m*(m+1)/2;for(auto*t:{&F,&G,&H}){t->resize(np*(NTH+1));rd(t->data(),4,t->size());}Z.resize((size_t)BS*BS*ZB);rd(Z.data(),4,Z.size());rd(&ng,4,1);gx.resize(ng);gs.resize(ng);rd(gx.data(),8,ng);rd(gs.data(),8,ng);rd(&c0,8,1);fclose(fp);
  auto blk=[&](vector<f>&t,vector<f>&b){b.resize(np*(NTH/BL));
    #pragma omp parallel for num_threads(8)
    for(size_t p=0;p<np;p++)for(int k=0;k<NTH/BL;k++)b[p*(NTH/BL)+k]=*max_element(&t[p*(NTH+1)+k*BL],&t[p*(NTH+1)+k*BL]+BL);};blk(F,Fb);blk(H,Hb);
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
  {map<int,array<D,3>> lc;vector<pair<long,Box>> lb;while(omp_get_wtime()<te){size_t i=nx++;if(i>=Q.size())break;long lf=0,ev=0,fl=0;D wf=-1e9;Box fb{};
    auto rec=[&](auto&&self,Box q,D B,int d)->void{if(lf+fl>CAP)return;if(B<=target){lf++;return;}if(d>70){fl++;if(B>wf&&B<1e8){wf=B;fb=q;}return;}
      D bs=1e18;Box p1,p2;D b1=0,b2=0;bool h1=0,h2=0;D wm=0;for(int k=0;k<3;k++)wm=max(wm,q.b[k]-q.a[k]);
      for(int k=0;k<3;k++){D w=q.b[k]-q.a[k];if(w<1e-8||w<.05*wm)continue;Box a,b;split(q,k,a,b);bool ha=tight(a),hb=tight(b);D u=ha?bound(a):-1e9,x=hb?bound(b):-1e9;ev+=2;D z=max(u,x);if(z<1e8)z+=.3*max(min(u,x),target-3);else{int i,j;z=1e12-nodesin(q.a[k],q.b[k],i,j)*1e9;}if(z<bs){bs=z;p1=a;p2=b;b1=u;b2=x;h1=ha;h2=hb;}}
      if(bs>=1e18){fl++;if(B>wf&&B<1e8){wf=B;fb=q;}return;}if(h1)self(self,p1,b1,d+1);if(h2)self(self,p2,b2,d+1);};
    Box q=Q[i];if(tight(q))rec(rec,q,bound(q),0);leaves+=lf;evals+=ev;fails+=fl;done++;D z=q.a[2];int k=z<.01?0:z<.05?1:z<.3?2:z<1?3:z<1.9?4:z<2.1?5:z<4.2?6:z<10?7:8;auto&A=lc[k];A[0]+=lf;A[1]+=fl;A[2]++;if(fl)lb.push_back({fl,fb});if(lf+fl>CAP)lb.push_back({-lf,q});}
   #pragma omp critical
   {for(auto&[k,a]:lc)for(int j=0;j<3;j++)cat[k][j]+=a[j];big.insert(big.end(),lb.begin(),lb.end());}}
  D fr=(D)done/Q.size();printf("target %g: subtrees done %ld (%.2f%%), leaves %ld, unresolved %ld, evaluations %ld, %.0fs => estimate %.3g leaves in all, %.3g unresolved\n",target,(long)done,100*fr,(long)leaves,(long)fails,(long)evals,omp_get_wtime()-t0,pre+leaves/fr,fails/fr);
  const char*nm[]={"<.01","<.05","<.3","<1","<1.9","~2","<4.2","<10",">10"};for(auto&[k,a]:cat)printf("  smallest side %-5s subtrees %.0f leaves %.0f (est %.3g) unresolved %.0f\n",nm[k],a[2],a[0],a[0]/fr,a[1]);
  sort(big.begin(),big.end(),[](auto&a,auto&b){return labs(a.first)>labs(b.first);});for(size_t i=0;i<min<size_t>(8,big.size());i++){auto&q=big[i].second;printf("  %s %ld [%.6f,%.6f][%.6f,%.6f][%.6f,%.6f] bound %.3f\n",big[i].first<0?"capped":"unresolved",labs(big[i].first),q.a[0],q.b[0],q.a[1],q.b[1],q.a[2],q.b[2],bound(q));}}
#endif
