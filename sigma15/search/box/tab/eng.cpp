// eng.cpp : Strings.bound of gram2.py as one fast program (same formulas; test: teng.py). Build: g++ -O3 -march=native -ffast-math -fopenmp -shared -fPIC -o eng.so eng.cpp   (needs AVX-512)
// spec(side, ...) : spectra of the fields of a list of cells, ordered by frequency; prod(...) : bound of all pairs of two such lists at the angles of T (1025 nodes, 1024 angle cells).
// Correlation c[k] = sum_i x_i y_{i+k}, spectrum conj(X) Y. Node quantities are averaged over k and -k: real part. Cell quantities over k and -k-1: real part of C exp(-i w/2), then exp(i w/2) again; the phases are put on the second side.
#include <cmath>
#include <vector>
#include <algorithm>
#include <cstring>
#include <cstdint>
#include <cstdlib>
#include <immintrin.h>
#include <omp.h>
using namespace std; typedef float f; static const int L=16; // signals (complex) per batch
struct Tw{int n;vector<f> c,s;};static Tw&tw(int n){static Tw T[32];int b=__builtin_ctz(n);
  #pragma omp critical(twid)
  if(T[b].n!=n){T[b].c.resize(n);T[b].s.resize(n);for(int i=0;i<n;i++){T[b].c[i]=cos(2*M_PI*i/n);T[b].s[i]=-sin(2*M_PI*i/n);}T[b].n=n;}return T[b];}
// Stockham, radix 4 with a radix 2 step first if needed; re, im [n][L]; sign -1 forward, +1 backward; the result is in (re, im)
static void fft(f*re,f*im,f*r2,f*i2,int n,int sg,const Tw&T){int s=1,m=n;f*a=re,*b=im,*c=r2,*d=i2;f S=sg<0?1.f:-1.f;
  if(__builtin_ctz(n)&1){int h=m/2;for(int p=0;p<h;p++){f wr=T.c[p*s],wi=S*T.s[p*s];f*x=a+p*L,*y=a+(p+h)*L,*xi=b+p*L,*yi=b+(p+h)*L,*o=c+2*p*L,*oi=d+2*p*L,*q=o+L,*qi=oi+L;
      #pragma omp simd
      for(int l=0;l<L;l++){f u=x[l]-y[l],v=xi[l]-yi[l];o[l]=x[l]+y[l];oi[l]=xi[l]+yi[l];q[l]=u*wr-v*wi;qi[l]=u*wi+v*wr;}}m=h;s=2;swap(a,c);swap(b,d);}
  while(m>1){int h=m/4;for(int p=0;p<h;p++){f w1r=T.c[p*s],w1i=S*T.s[p*s],w2r=T.c[2*p*s],w2i=S*T.s[2*p*s],w3r=T.c[3*p*s],w3i=S*T.s[3*p*s];
      for(int q=0;q<s;q++){const f*A=a+(q+s*p)*L,*Ai=b+(q+s*p)*L,*B=a+(q+s*(p+h))*L,*Bi=b+(q+s*(p+h))*L,*C=a+(q+s*(p+2*h))*L,*Ci=b+(q+s*(p+2*h))*L,*E=a+(q+s*(p+3*h))*L,*Ei=b+(q+s*(p+3*h))*L;f*o=c+(q+s*4*p)*L,*oi=d+(q+s*4*p)*L;
        #pragma omp simd
        for(int l=0;l<L;l++){f ar=A[l]+C[l],ai=Ai[l]+Ci[l],br=A[l]-C[l],bi=Ai[l]-Ci[l],cr=B[l]+E[l],ci=Bi[l]+Ei[l],dr=(Bi[l]-Ei[l])*S,di=-(B[l]-E[l])*S; // -i S (B - E)
          o[l]=ar+cr;oi[l]=ai+ci;f x=br+dr,y=bi+di;o[l+s*L]=x*w1r-y*w1i;oi[l+s*L]=x*w1i+y*w1r;x=ar-cr;y=ai-ci;o[l+2*s*L]=x*w2r-y*w2i;oi[l+2*s*L]=x*w2i+y*w2r;x=br-dr;y=bi-di;o[l+3*s*L]=x*w3r-y*w3i;oi[l+3*s*L]=x*w3i+y*w3r;}}}
    m=h;s*=4;swap(a,c);swap(b,d);}
  if(a!=re){memcpy(re,a,sizeof(f)*n*L);memcpy(im,b,sizeof(f)*n*L);}}
static inline int pad(int x){return (x+15)&~15;}
// columns: group 1 (main): 2 n; group 2 (dist, rest): 8 n; group 3 (cov n, form of E n, angle n): 6 n
extern "C" void sizes(int n,int na,long*o){long nf=na/2+1;o[0]=pad(2*n);o[1]=pad(8*n);o[2]=pad(6*n);o[3]=nf*(3*o[0]+o[1]+o[2]);} // floats per cell (3 rows in group 1: second side m0, m1, ec; the first side uses 2)
// coefficients per string x: partners p0[x], p1[x] (-1: none) with c (signed), a = |c|, v (covariance), e (form of E)
extern "C" void spec(int side,const int16_t*base,long stride,const long*ix,int nI,int n,int na,const int*pt,const f*c,const f*v,const f*e,f*out,int th){
  long sz[4];sizes(n,na,sz);int nf=na/2+1;long C1=sz[0],C2=sz[1],C3=sz[2];f*G1=out,*G2=out+(long)nf*nI*3*C1,*G3=G2+(long)nf*nI*C2;const Tw&T=tw(na);
  // the padding columns must be zero
  #pragma omp parallel for num_threads(th)
  for(int w=0;w<nf;w++){for(int r=0;r<(side?3:2)*nI;r++)for(long k=2*n;k<C1;k++)G1[((long)w*nI*(side?3:2)+r)*C1+k]=0;for(int r=0;r<nI;r++){for(long k=8L*n;k<C2;k++)G2[((long)w*nI+r)*C2+k]=0;for(long k=6L*n;k<C3;k++)G3[((long)w*nI+r)*C3+k]=0;}}
  #pragma omp parallel num_threads(th)
  {vector<f> re((size_t)na*L),im((size_t)na*L),r2((size_t)na*L),i2((size_t)na*L);struct Sg{int x,k;};vector<Sg> sg;for(int x=0;x<n;x++)for(int k=0;k<(side?10:8);k++)sg.push_back({x,k});int nb=(sg.size()+2*L-1)/(2*L);
   #pragma omp for collapse(2) schedule(dynamic,4)
   for(int i=0;i<nI;i++)for(int b=0;b<nb;b++){const int16_t*M=base+ix[i]*stride;fill(re.begin(),re.end(),0.f);fill(im.begin(),im.end(),0.f);
     auto fld=[&](int x,int k){return M+((long)x*13+k)*na;};int i0=b*2*L,i1=min((int)sg.size(),i0+2*L);
     for(int z=i0;z<i1;z++){int l=(z-i0)/2;f*o=((z-i0)&1?im.data():re.data())+l;int x=sg[z].x,k=sg[z].k;
       if(!side){static const int F[8]={0,1,2,4,5,6,7,8};const int16_t*q=fld(x,F[k]);if(k==7&&pt[2*x+0]<-1)continue;for(int t=0;t<na;t++)o[t*L]=q[t];}
       else{static const int F[10]={0,1,12,3,2,6,5,10,11,9};for(int j=0;j<2;j++){int y=pt[2*x+j];if(y<0)continue;f w=k<3?-c[2*x+j]:k==7?v[2*x+j]:k==8?e[2*x+j]:fabsf(c[2*x+j]);if(w==0)continue;const int16_t*q=fld(y,F[k]);
           if(k==3||k==5){const int16_t*A=fld(y,0),*B=fld(y,1),*E=fld(y,12);auto e=[&](int t){return (int)E[t&(na-1)];};for(int t=0;t<na;t++){int tp=(t+1)&(na-1),d=e(t+1)-e(t),dm=e(t)-e(t-1),dp=e(t+2)-e(t+1); // digits used, shifted by delta: (1-delta) m_t + delta m_{t+1} + ec_{t+1} - ec_t
               int z=k==3?max(abs(A[tp]-A[t]),abs(B[tp]-B[t]))+max(abs(dp-d),abs(d-dm)):max(abs((int)A[t]),abs((int)B[t]))+max(abs(d),abs(dm));o[t*L]+=w*z;}}
           else for(int t=0;t<na;t++)o[t*L]+=w*q[t];}}}
     fft(re.data(),im.data(),r2.data(),i2.data(),na,-1,T);
     for(int w=0;w<nf;w++){int w2=(na-w)&(na-1);const f*R=&re[(size_t)w*L],*I=&im[(size_t)w*L],*R2=&re[(size_t)w2*L],*I2=&im[(size_t)w2*L];f ch=cos(M_PI*w/na),sh=sin(M_PI*w/na),wt=(w==0||w==na/2)?1.f:1.f;(void)wt;
       for(int z=i0;z<i1;z++){int l=(z-i0)/2;f xr,xi;if(!((z-i0)&1)){xr=(R[l]+R2[l])/2;xi=(I[l]-I2[l])/2;}else{xr=(I[l]+I2[l])/2;xi=(R2[l]-R[l])/2;}int x=sg[z].x,k=sg[z].k;f*o;
         if(!side){ // m0 m1 | dl st rs up | w sE ; st also for the angle
           if(k<2)o=G1+((long)w*nI*2+2*i+k)*C1+2*x;else if(k<6)o=G2+((long)w*nI+i)*C2+2*((long)(k-2)*n+x);else o=G3+((long)w*nI+i)*C3+2*((long)(k-6)*n+x);o[0]=xr;o[1]=xi;if(k==3){o=G3+((long)w*nI+i)*C3+2*(2L*n+x);o[0]=xr;o[1]=xi;}}
         else{ // -c m0, -c m1, -c ec | g (for dl), dl (for st), up (for rs), rs (for up) | wy, wyE, eh
           if(k==2){f a=-2*sh*xi,d=2*sh*xr;xr=a;xi=d;} // 2 i sin(w/2)
           else if(k==7||k==8){f a=xr*ch+xi*sh,d=xi*ch-xr*sh;xr=a;xi=d;} // exp(-i w/2)
           else if(k==9){f a=xr*ch-xi*sh,d=xi*ch+xr*sh;xr=a;xi=d;} // exp(i w/2)
           if(k<3)o=G1+((long)w*nI*3+3*i+k)*C1+2*x;else if(k<7)o=G2+((long)w*nI+i)*C2+2*((long)(k-3)*n+x);else o=G3+((long)w*nI+i)*C3+2*((long)(k-7)*n+x);o[0]=xr;o[1]=xi;}}}}
  }}
static void dots(const f*A,int nA,const f*B,int nB,long c,f*o){ // o[i nB + j] = A_i . B_j
  for(int i=0;i<nA;i+=4)for(int j=0;j<nB;j+=4){int p=min(4,nA-i),q=min(4,nB-j);__m512 s[4][4];for(auto&r:s)for(auto&x:r)x=_mm512_setzero_ps();const f*a=A+i*c,*b=B+j*c;
    if(p==4&&q==4)for(long k=0;k<c;k+=16){__m512 x0=_mm512_loadu_ps(a+k),x1=_mm512_loadu_ps(a+c+k),x2=_mm512_loadu_ps(a+2*c+k),x3=_mm512_loadu_ps(a+3*c+k);for(int t=0;t<4;t++){__m512 y=_mm512_loadu_ps(b+t*c+k);s[0][t]=_mm512_fmadd_ps(x0,y,s[0][t]);s[1][t]=_mm512_fmadd_ps(x1,y,s[1][t]);s[2][t]=_mm512_fmadd_ps(x2,y,s[2][t]);s[3][t]=_mm512_fmadd_ps(x3,y,s[3][t]);}}
    else for(int u=0;u<p;u++)for(int t=0;t<q;t++)for(long k=0;k<c;k+=16)s[u][t]=_mm512_fmadd_ps(_mm512_loadu_ps(a+u*c+k),_mm512_loadu_ps(b+t*c+k),s[u][t]);
    for(int u=0;u<p;u++)for(int t=0;t<q;t++)o[(long)(i+u)*nB+j+t]=_mm512_reduce_add_ps(s[u][t]);}}
// U [nI, nJ, 2, 2, 1025]: main + node losses at the nodes pi k / 1024; V [nI, nJ, 2, 1024]: const + losses of the angle cells
extern "C" void prod(const f*X,const f*Y,int nI,int nJ,int n,int na,double unit,f*U,f*V,int th){
  long sz[4];sizes(n,na,sz);int nf=na/2+1;long C1=sz[0],C2=sz[1],C3=sz[2];const f*X1=X,*X2=X+(long)nf*nI*3*C1,*X3=X2+(long)nf*nI*C2,*Y1=Y,*Y2=Y+(long)nf*nJ*3*C1,*Y3=Y2+(long)nf*nJ*C2;long np=(long)nI*nJ;vector<f> R((size_t)nf*np*8);const Tw&T=tw(na);f sc=unit*unit/na/na;
  #pragma omp parallel num_threads(th)
  {vector<f> o1((size_t)6*np),o2(np),o3(np);
   #pragma omp for schedule(dynamic,2)
   for(int w=0;w<nf;w++){dots(X1+(long)w*nI*2*C1,2*nI,Y1+(long)w*nJ*3*C1,3*nJ,C1,o1.data());dots(X2+(long)w*nI*C2,nI,Y2+(long)w*nJ*C2,nJ,C2,o2.data());dots(X3+(long)w*nI*C3,nI,Y3+(long)w*nJ*C3,nJ,C3,o3.data());f*r=&R[(size_t)w*np*8];
     for(int i=0;i<nI;i++)for(int j=0;j<nJ;j++){f*q=r+((long)i*nJ+j)*8;for(int p=0;p<2;p++){const f*s=&o1[(size_t)(2*i+p)*3*nJ+3*j];q[2*p]=s[0];q[2*p+1]=s[1];q[4+p]=s[2];}q[6]=o2[(size_t)i*nJ+j];q[7]=o3[(size_t)i*nJ+j];}}
   // back to the angles: 4 pairs = 16 complex signals: (m00, m01), (m10, m11), (ec0, ec1), (node loss, cell loss)
   vector<f> re((size_t)na*L),im((size_t)na*L),r2((size_t)na*L),i2((size_t)na*L),nd(1025*5),ce(1024*3);int h=na/2;
   #pragma omp for schedule(dynamic,1)
   for(long b=0;b<np;b+=4){int m=min(4L,np-b);fill(re.begin(),re.end(),0.f);fill(im.begin(),im.end(),0.f);
     for(int w=0;w<nf;w++){f ch=cos(M_PI*w/na),sh=sin(M_PI*w/na);int w2=(na-w)&(na-1);for(int t=0;t<m;t++){const f*q=&R[((size_t)w*np+b+t)*8];f*a=&re[(size_t)w*L+4*t],*d=&im[(size_t)w*L+4*t],*a2=&re[(size_t)w2*L+4*t],*d2=&im[(size_t)w2*L+4*t];
         f z[4][2];z[0][0]=q[0];z[0][1]=q[1];z[1][0]=q[2];z[1][1]=q[3]; // real and even spectra
         a[0]=q[0];d[0]=q[1];a[1]=q[2];d[1]=q[3];a2[0]=q[0];d2[0]=q[1];a2[1]=q[2];d2[1]=q[3];
         // spectrum of the cell quantities: e^{iw/2} r; pair (s1, s2) -> s1 + i s2
         a[2]=q[4]*ch-q[5]*sh;d[2]=q[4]*sh+q[5]*ch;f x=q[4]*ch+q[5]*sh,y=-q[4]*sh+q[5]*ch;if(w2!=w){a2[2]=x;d2[2]=y;}
         a[3]=q[6]-q[7]*sh;d[3]=q[7]*ch;x=q[6]+q[7]*sh;y=q[7]*ch;if(w2!=w){a2[3]=x;d2[3]=y;}(void)z;}}
     fft(re.data(),im.data(),r2.data(),i2.data(),na,1,T);
     for(int t=0;t<m;t++){f*u=U+(b+t)*4*1025,*v=V+(b+t)*2*1024;auto g=[&](int k,int s){return ((s&1)?im:re)[(size_t)k*L+4*t+s/2]*sc;}; // s: 0..3 main, 4,5 const, 6 node loss, 7 cell loss
       auto node=[&](int k,int s){return g(k,s)+g(k,6);};auto cell=[&](int k,int s){return g(k,4+s)+g(k,7);};
       if(h<=1024){int r=1024/h;for(int s=0;s<4;s++)for(int k=0;k<h;k++){f x=node(k,s),y=node(k+1,s);for(int j=0;j<r;j++)u[s*1025+k*r+j]=x+(y-x)*j/r;}for(int s=0;s<4;s++)u[s*1025+1024]=node(h,s);for(int s=0;s<2;s++)for(int k=0;k<h;k++){f x=cell(k,s);for(int j=0;j<r;j++)v[s*1024+k*r+j]=x;}}
       else{int r=h/1024;for(int s=0;s<4;s++)for(int k=0;k<=1024;k++){f x=-1e30f;for(int j=max(0,k*r-r+1);j<=min(h,k*r+r-1);j++)x=max(x,node(j,s));u[s*1025+k]=x;}for(int s=0;s<2;s++)for(int k=0;k<1024;k++){f x=-1e30f;for(int j=0;j<r;j++)x=max(x,cell(k*r+j,s));v[s*1024+k]=x;}}}}
  }}
