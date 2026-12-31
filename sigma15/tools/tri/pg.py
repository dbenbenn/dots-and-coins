s=open('base.cpp').read(); i=s.index('struct Box{D a[3],b[3];}'); head=s[:i]
# loader copied from main
ld=s[s.index('  nd.resize(m);cell.resize(m);'):s.index('  auto blk=')]
code=r'''
// Prototype of the Lean checker: box = one cell of nodes per side, local dyadic coordinates (LB bits); multi-affine majorant, maximum over 8 vertices.
const int LB=12, LN=1<<LB; vector<vector<array<f,2>>> Mj; // Mj[i][heap index]: values at both ends of a line above the side function on the dyadic interval
D sv(int i,int a){D r=nd[i]+(nd[i+1]-nd[i])*a/LN;int k=min(ng-1,max(1,(int)(upper_bound(gx.begin(),gx.end(),r)-gx.begin())));D w=(r-gx[k-1])/(gx[k]-gx[k-1]);return gs[k-1]*(1-w)+gs[k]*w;}
void sides(){Mj.resize(m-1);
 #pragma omp parallel for schedule(dynamic) num_threads(8)
 for(int i=0;i<m-1;i++){vector<D> v(LN+1);for(int a=0;a<=LN;a++)v[a]=sv(i,a); // knots of S between grid points: raise neighbors
  int k0=upper_bound(gx.begin(),gx.end(),nd[i])-gx.begin();for(int k=k0;k<ng&&gx[k]<nd[i+1];k++){D x=(gx[k]-nd[i])/(nd[i+1]-nd[i])*LN;int a=min(LN-1,(int)x);D w=x-a,e=gs[k]-(v[a]*(1-w)+v[a+1]*w);if(e>0){v[a]+=e;v[a+1]+=e;}}
  Mj[i].resize(2*LN);for(int l=0;l<=LB;l++){int n=LN>>l;for(int j=0;j<(1<<l);j++){D A=v[j*n],B=v[j*n+n],e=0;for(int a=1;a<n;a++)e=max(e,v[j*n+a]-(A+(B-A)*a/n));Mj[i][(1<<l)+j]={(f)(A+e),(f)(B+e)};}}}}
struct Bx{int l[3],j[3];}; // interval j of level l
long NEV; struct Tri{int c[3];};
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
int main(int c,char**v){double CZ=atof(getenv("CZ")?getenv("CZ"):".1");FILE*fp=fopen(v[1],"rb");int hd[4];auto rd=[&](void*p,size_t s,size_t n){if(fread(p,s,n,fp)!=n){puts("read");exit(1);}};rd(hd,4,4);m=hd[0];NTH=hd[1];BS=hd[2];ZB=hd[3];target=atof(v[2]);D secs=atof(v[3]);int th=atoi(v[4]);int FR=c>5?atoi(v[5]):1;
'''+ld+r'''
 sides();double t0=omp_get_wtime(),te=t0+secs;atomic<long> lf{0},ev{0},fl{0},rt{0},r1{0};atomic<int> nx{0};int dep=0;vector<array<D,4>> bad;
 #pragma omp parallel num_threads(th)
 {long l_=0,e_=0,f_=0,r_=0,r1_=0;int dm=0;for(;;){int i=nx++;if(i>=m-1)break;for(int j=0;j<=i;j++)for(int k=0;k<=j;k++){if(nd[k]<CZ-1e-9)continue;if(nd[i]>=nd[j+1]+nd[k+1])continue;if(FR>1&&(i*1000003u+j*10007u+k*101u)%FR)continue;if(omp_get_wtime()>te)break;Tri T{{i,j,k}};r_++;long ff=0;
   auto rec=[&](auto&&S,Bx b,D B,int d)->void{if(ff>20)return;if(B<=target){l_++;if(!d)r1_++;return;}dm=max(dm,d);if(d>=30){ff++;return;}D bs=1e18;Bx p,q;D b1=0,b2=0;int bk=-1;
     for(int s=0;s<3;s++){if(b.l[s]>=LB)continue;Bx a=b,c=b;a.l[s]++;c.l[s]++;a.j[s]*=2;c.j[s]=a.j[s]+1;D u,x,E[3][2];ends(T,a,E);u=empty_(E)?-1e9:bnd(T,a);ends(T,c,E);x=empty_(E)?-1e9:bnd(T,c);e_+=2;D z=max(u,x)+.3*max(min(u,x),target-3);if(z<bs){bs=z;bk=s;p=a;q=c;b1=u;b2=x;}}
     if(bk<0){ff++;return;}S(S,p,b1,d+1);S(S,q,b2,d+1);};
   Bx b{{0,0,0},{0,0,0}};e_++;rec(rec,b,bnd(T,b),0);f_+=ff;}}
  lf+=l_;ev+=e_;fl+=f_;rt+=r_;r1+=r1_;
  #pragma omp critical
  dep=max(dep,dm);}
 printf("target %g: %ld triples (%ld at once), leaves %ld, evals %ld, unresolved %ld, depth %d, %.0fs%s\n",target,(long)rt,(long)r1,(long)lf,(long)ev,(long)fl,dep,omp_get_wtime()-t0,omp_get_wtime()>te?" TIME UP":"");}
'''
open('pg.cpp','w').write(head+code)
