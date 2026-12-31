// thin FILE.bin TARGET SECONDS THREADS [MAXCELLS] : part D for thin triangles, shortest side c <= CT (.05), longest a >= RT*c (4).
// Coordinates: a, c, phi = angle between them (<= 90 degrees since a >= b). The angles at the ends of c are phi and pi - phi - psi, taken together on the grid of angles. c runs down to 0.
#define NOMAIN
#include "bbt.cpp"
struct TB{D a0,a1,c0,c1;int t0,t1;}; // phi in grid steps pi/NTH
D sinT(int t){return sin(t*M_PI/NTH);} D cosT(int t){return cos(t*M_PI/NTH);}
// exact range of b (increasing in a and phi, convex in c) and of psi = angle between a and b, in grid steps [w0, w1]
bool rngs(const TB&q,D&b0,D&b1,int&w0,int&w1){D k0=cosT(q.t0),k1=cosT(q.t1),cm=min(q.c1,max(q.c0,q.a0*k0));auto B=[](D a,D c,D k){return sqrt(max(0.,a*a+c*c-2*a*c*k));};
  b0=max(B(q.a0,cm,k0),q.c0);b1=min(q.a1,max(B(q.a1,q.c0,k1),B(q.a1,q.c1,k1)));if(b0>b1+1e-13)return false;b1=max(b0,b1);
  // tan psi = c sin phi / (a - c cos phi); increasing in c, decreasing in a; sin psi = c sin phi / b
  D p1=min(M_PI/3,min(asin(min(1.,q.c1*sinT(q.t1)/max(b0,1e-12))),1e9)),p0=asin(min(1.,q.c0*sinT(q.t0)/max(b1,1e-12)));w0=(int)floor(p0/M_PI*NTH);w1=min(NTH,(int)ceil(p1/M_PI*NTH));w0=min(w0,w1);return true;}
int wt1(int i0,int i1,D r,D&a){int i=i0;while(i<i1-1&&nd[i+1]<=r)i++;a=max(0.,min(1.,(r-nd[i])/(nd[i+1]-nd[i])));return i;}
struct Ax{int i0,i1,np;D p[64],a[64];int ix[64];D mid,h;Ax(D lo,D hi){lo=max(lo,nd[0]);hi=max(hi,lo);nodesin(lo,hi,i0,i1);np=0;p[np++]=lo;for(int i=i0+1;i<i1;i++)if(nd[i]>lo&&nd[i]<hi)p[np++]=nd[i];p[np++]=hi;for(int i=0;i<np;i++)ix[i]=wt1(i0,i1,p[i],a[i])-i0;mid=(lo+hi)/2;h=(hi-lo)/2;}};
// U nodal (nx*ny) -> max of (interpolated U - slopes)
D fit(const Ax&X,const Ax&Y,const D*U,D sx,D sy){int ny=Y.i1-Y.i0+1;D c=-1e18;for(int i=0;i<X.np;i++)for(int j=0;j<Y.np;j++){const D*u=U+X.ix[i]*ny+Y.ix[j];D a=X.a[i],b=Y.a[j];c=max(c,(1-a)*((1-b)*u[0]+b*u[1])+a*((1-b)*u[ny]+b*u[ny+1])-sx*(X.p[i]-X.mid)-sy*(Y.p[j]-Y.mid));}return c;}
void slopes(const Ax&X,const Ax&Y,const D*U,D&sx,D&sy){D v[2][2];int ny=Y.i1-Y.i0+1;for(int s=0;s<2;s++)for(int t=0;t<2;t++){int i=s?X.np-1:0,j=t?Y.np-1:0;const D*u=U+X.ix[i]*ny+Y.ix[j];D a=X.a[i],b=Y.a[j];v[s][t]=(1-a)*((1-b)*u[0]+b*u[1])+a*((1-b)*u[ny]+b*u[ny+1]);}sx=X.h>0?(v[1][0]+v[1][1]-v[0][0]-v[0][1])/(4*X.h):0;sy=Y.h>0?(v[0][1]+v[1][1]-v[0][0]-v[1][0])/(4*Y.h):0;}
D zmax(const Ax&X,const Ax&Y,int t0,int t1){int z0=zix[max(0,min(NTH-1,t0))],z1=max(z0,zix[max(0,min(NTH-1,t1-1))]);f z=-1e30f;for(int i=cell[X.i0];i<=cell[X.i1-1];i++)for(int j=cell[Y.i0];j<=cell[Y.i1-1];j++)z=max(z,zcell(i,j,X.mid-X.h,X.mid+X.h,Y.mid-Y.h,Y.mid+Y.h,z0,z1));return z;}
D tb(const TB&q){D b0,b1;int w0,w1;if(!rngs(q,b0,b1,w0,w1))return -1e9;int i,j;int w=w1-w0;D c0_=max(q.c0,nd[0]),c1_=max(q.c1,nd[0]);if(nodesin(q.a0,q.a1,i,j)>MC||nodesin(max(b0,nd[0]),b1,i,j)>MC||nodesin(c0_,c1_,i,j)>MC)return 1e9;
  Ax A(q.a0,q.a1),B(b0,b1),C(c0_,c1_);D sA=0,sB=0,sC=0,tot=c0;static thread_local vector<D> U;int st=NTH+1,ny=C.i1-C.i0+1;
  // far corner: a, b, angle in [0, psi]
  {int nx=A.i1-A.i0+1,nz=B.i1-B.i0+1;U.resize(nx*nz);for(int i=0;i<nx;i++)for(int j=0;j<nz;j++){size_t p=pid(A.i0+i,B.i0+j);U[i*nz+j]=rmax(&F[p*st],&Fb[p*(NTH/BL)],w0,w1);}D x,y;slopes(A,B,U.data(),x,y);tot+=fit(A,B,U.data(),x,y)+zmax(A,B,w0,w1);sA+=x;sB+=y;}
  // the two corners at c: linear parts from the middle angle, then the maximum over the grid of the sum (+ .02 for angles between grid points)
  int nx=A.i1-A.i0+1,nz=B.i1-B.i0+1,tm=(q.t0+q.t1)/2;D xa,ya,xb,yb;U.resize(nx*ny);for(int i=0;i<nx;i++)for(int j=0;j<ny;j++)U[i*ny+j]=F[pid(A.i0+i,C.i0+j)*st+tm];slopes(A,C,U.data(),xa,ya);
  U.resize(nz*ny);for(int i=0;i<nz;i++)for(int j=0;j<ny;j++)U[i*ny+j]=F[pid(B.i0+i,C.i0+j)*st+max(0,NTH-tm-(w0+w1)/2)];slopes(B,C,U.data(),xb,yb);
  D best=-1e18;static thread_local vector<D> Q2;Q2.assign(q.t1-q.t0+1+w,0);U.resize(nz*ny);for(int s=0;s<(int)Q2.size();s++){int t=max(0,NTH-q.t0-w0-s);for(int i=0;i<nz;i++)for(int j=0;j<ny;j++)U[i*ny+j]=F[pid(B.i0+i,C.i0+j)*st+t];Q2[s]=fit(B,C,U.data(),xb,yb);}
  U.resize(nx*ny);for(int t=q.t0;t<=q.t1;t++){for(int i=0;i<nx;i++)for(int j=0;j<ny;j++)U[i*ny+j]=F[pid(A.i0+i,C.i0+j)*st+t];D v=fit(A,C,U.data(),xa,ya),z=-1e18;for(int s=0;s<=w;s++)z=max(z,Q2[t-q.t0+s]);best=max(best,v+z);}
  tot+=best+.02+zmax(A,C,q.t0,q.t1)+zmax(B,C,max(0,NTH-q.t1-w1),NTH-q.t0-w0);sA+=xa;sB+=xb;sC+=ya+yb;
  return tot+sidemax(q.a0,q.a1,A.mid,sA)+sidemax(max(b0,nd[0]),max(b1,nd[0]),B.mid,sB)+sidemax(c0_,c1_,C.mid,sC);}
bool good(TB&q){q.c1=min(q.c1,q.a1/RT);if(q.c1<q.c0||(q.c0>0&&q.c1<=q.c0))return false;q.a0=max(q.a0,RT*q.c0);if(q.a0>=q.a1)return false;return q.a1>nd[0];}
int main(int c,char**v){CT=.05;if(getenv("CT"))CT=atof(getenv("CT"));if(getenv("RT"))RT=atof(getenv("RT"));FILE*fp=fopen(v[1],"rb");int hd[4];auto rd=[&](void*p,size_t s,size_t n){if(fread(p,s,n,fp)!=n){puts("read");exit(1);}};rd(hd,4,4);m=hd[0];NTH=hd[1];BS=hd[2];ZB=hd[3];target=atof(v[2]);D secs=atof(v[3]);int th=atoi(v[4]);if(c>5)MC=atoi(v[5]);
  nd.resize(m);cell.resize(m);rd(nd.data(),8,m);rd(cell.data(),4,m);zix.resize(NTH);rd(zix.data(),4,NTH);size_t np=(size_t)m*(m+1)/2;F.resize(np*(NTH+1));rd(F.data(),4,F.size());Z.resize((size_t)BS*BS*ZB);rd(Z.data(),4,Z.size());rd(&ng,4,1);gx.resize(ng);gs.resize(ng);rd(gx.data(),8,ng);rd(gs.data(),8,ng);rd(&c0,8,1);readsplit(fp);fclose(fp);
  Fb.resize(np*(NTH/BL));for(size_t p=0;p<np;p++)for(int k=0;k<NTH/BL;k++)Fb[p*(NTH/BL)+k]=*max_element(&F[p*(NTH+1)+k*BL],&F[p*(NTH+1)+k*BL]+BL);
  sp.push_back(gs);for(int k=1;(1<<k)<=ng;k++){vector<D> q(ng-(1<<k)+1);for(size_t i=0;i<q.size();i++)q[i]=max(sp[k-1][i],sp[k-1][i+(1<<(k-1))]);sp.push_back(q);}
  if(c>6){D x[4];int t,u;while(scanf("%lf %lf %lf %lf %d %d",x,x+1,x+2,x+3,&t,&u)==6)printf("%.6f\n",tb({x[0],x[1],x[2],x[3],t,u}));return 0;}
  vector<TB> Q;D RG=getenv("RG")?atof(getenv("RG")):.1;int PB=getenv("PB")?atoi(getenv("PB")):64;vector<D> cs{0,nd[0]};while(cs.back()<CT)cs.push_back(min(CT,cs.back()*(1+3*RG)));vector<D> as{nd[0]};while(as.back()<56)as.push_back(min(56.,min(as.back()*(1+1.5*RG),as.back()+RG)));
  for(size_t i=0;i+1<cs.size();i++)for(size_t j=0;j+1<as.size();j++)for(int t=0;t<NTH/2;t+=PB)Q.push_back({as[j],as[j+1],cs[i],cs[i+1],t,t+PB});mt19937 rg(1);shuffle(Q.begin(),Q.end(),rg);
  D st=omp_get_wtime(),te=st+secs;atomic<size_t> nx{0};atomic<long> done{0},leaves{0},fails{0};struct Fl{D b;TB q;};vector<Fl> fl;map<int,array<long,2>> cat;
  #pragma omp parallel num_threads(th)
  {vector<Fl> lo;map<int,array<long,2>> lc;while(omp_get_wtime()<te){size_t i=nx++;if(i>=Q.size())break;long lf=0,ff=0;Fl w{-1e9,{}};vector<array<D,3>> du;auto dm=[&](const TB&q){if(du.size()<50){D a=(q.a0+q.a1)/2,c=(q.c0+q.c1)/2,t=(q.t0+q.t1)/2.*M_PI/NTH;du.push_back({a,sqrt(max(0.,a*a+c*c-2*a*c*cos(t))),c});}};
    auto rec=[&](auto&&self,TB q,D B,int d)->void{if(lf+ff>200000||ff>FCAP)return;if(B<=target){lf++;return;}if(d>70){ff++;dm(q);if(B>w.b&&B<1e8)w={B,q};return;}D bs=1e18;TB p1{},p2{};D b1=0,b2=0;bool h1=0,h2=0;
      for(int k=0;k<3;k++){TB a=q,b=q;if(k==0){if(q.a1-q.a0<1e-8)continue;D z=cut(q.a0,q.a1);a.a1=b.a0=z;}else if(k==1){if(q.c1-q.c0<max(1e-7,(q.a0>1?1e-5:.002)*q.a0))continue;D z=q.c0>0?cut(q.c0,q.c1):q.c1>.3*q.a1?q.c1*.5:q.c1*.25;a.c1=b.c0=z;}else{if(q.t1-q.t0<2)continue;a.t1=b.t0=(q.t0+q.t1)/2;}
        bool ha=good(a),hb=good(b);D u=ha?tb(a):-1e9,x=hb?tb(b):-1e9;int i,j;D z=max(u,x);if(z<1e8)z+=.3*max(min(u,x),target-3);else z=1e12-(k==0?nodesin(q.a0,q.a1,i,j):k==1?nodesin(max(q.c0,nd[0]),q.c1,i,j):0)*1e9;if(z<bs){bs=z;p1=a;p2=b;b1=u;b2=x;h1=ha;h2=hb;}}
      if(bs>=1e18){ff++;dm(q);if(B>w.b&&B<1e8)w={B,q};return;}if(h1)self(self,p1,b1,d+1);if(h2)self(self,p2,b2,d+1);};
    TB q=Q[i];if(good(q))rec(rec,q,tb(q),0);leaves+=lf;fails+=ff;done++;int k=Q[i].c1<=nd[0]?0:Q[i].c1<=.01?1:2;lc[k][0]+=lf;lc[k][1]+=ff;if(ff)lo.push_back(w);if(du.size())
   #pragma omp critical
   DU.insert(DU.end(),du.begin(),du.end());}
   #pragma omp critical
   {fl.insert(fl.end(),lo.begin(),lo.end());for(auto&[k,a]:lc)for(int j=0;j<2;j++)cat[k][j]+=a[j];}}
  D fr=(D)done/Q.size();printf("thin, target %g: roots done %ld of %zu (%.1f%%), leaves %ld, unresolved %ld, %.0fs => estimate %.3g leaves, %.3g unresolved\n",target,(long)done,Q.size(),100*fr,(long)leaves,(long)fails,omp_get_wtime()-st,leaves/fr,fails/fr);
  const char*nm[]={"c<=first node","<=.01","<=CT"};for(auto&[k,a]:cat)printf("  %s: leaves %ld unresolved %ld\n",nm[k],a[0],a[1]);
  sort(fl.begin(),fl.end(),[](auto&a,auto&b){return a.b>b.b;});for(size_t i=0;i<min<size_t>(14,fl.size());i+=1){auto&q=fl[i].q;printf("  unresolved: bound %.3f a [%.7f,%.7f] c [%.6f,%.6f] phi [%d,%d]/%d\n",fl[i].b,q.a0,q.a1,q.c0,q.c1,q.t0,q.t1,NTH);} dump();}
