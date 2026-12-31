// proto.cpp : prototype of a better pair bound by plain sampling (directions, levels, distances); not a sound program, only to measure losses.
// out per string and field [na]: see F_ below. Fields for the cell [a,b] of distances, sampled at PR+1 distances and NU x NV points of bin x band:
// 0,1 mean at the two ends; 2,3 linear mode in the direction, 4,5 linear mode in the level (ends); 6 largest |x - chord|; 7 |y - chord|; 8 sup sd; 9 sup sd without mode x; 10 without x, y;
// 11..13 the same three with quarter shifts of the tile; 14,15 lower and upper end of e(delta) = int_0^delta g - delta * mean; 16 sup |x(delta) - interpolation|, 17 for y; 18 dl: lower, 19 upper end of the cumulative chord error
#include <cmath>
#include <vector>
#include <algorithm>
#include <cstring>
using namespace std; typedef double D; static const D S3=1.7320508075688772,TP=2*M_PI; static const int FN=21; // 20: jump released at the end of a run of tiles with a chord error (partial sums restart)
struct Dk{D x,y;};
static void unc(const vector<Dk>&dk,D r,D q,D cu,D su,int n4,vector<float>&o){ // uncovered part of each quarter tile
  static thread_local vector<pair<D,D>> A;A.clear();o.assign(n4,1.f);bool full=false;
  for(auto&d:dk){D x=d.x+q*cu,y=d.y+q*su,R=hypot(x,y),c=(r*r+R*R-q*q)/(2*r*R);if(c>=1)continue;if(c<=-1){full=true;break;}D h=acos(c),f=atan2(y,x),s=f-h;s-=TP*floor(s/TP);A.push_back({s,s+2*h});}
  if(full){fill(o.begin(),o.end(),0.f);return;}
  sort(A.begin(),A.end());size_t m=A.size();for(size_t i=0;i<m;i++)if(A[i].second>TP)A.push_back({A[i].first-TP,A[i].second-TP});sort(A.begin(),A.end());D e=0,c=n4/TP;
  for(auto&a:A){D s=max(a.first,e),t=min(a.second,TP);if(t<=s)continue;e=t;s*=c;t*=c;long i=(long)s,j=min((long)t,(long)n4-1);if(i>=n4)continue;if(i==j)o[i]-=t-s;else{o[i]-=i+1-s;for(long k=i+1;k<j;k++)o[k]=0;o[j]-=t-j;}}
  for(auto&x:o)x=x<0?0:x;}
extern "C" void proto(D a,D b,int nu,int ns,int na,int nstr,const int*sl,const int*of,int PR,int NU,int NV,float*out,int th){
  int LR=(int)ceil((b+2.4)/S3)+1;vector<Dk> dk;for(int j=-LR;j<=LR;j++)for(int i=-2*LR;i<=2*LR;i++){D x=2*i+(j&1),y=j*S3,q=hypot(x,y);if(q>a-2.4&&q<b+2.4)dk.push_back({x,y});}
  D ds=1./36/ns;int n4=4*na;
  #pragma omp parallel for schedule(dynamic) num_threads(th) collapse(1)
  for(int bi=0;bi<nu;bi++){int nb=12*ns;vector<vector<float>> M(NU);vector<float> N,DD(n4);D u0=M_PI/6*bi/nu,hu=M_PI/6/nu;
    int k0=of[bi],k1=of[bi+1];for(int k=k0;k<k1;){int l=sl[2*k+1];int kd=-1,kn=-1;while(k<k1&&sl[2*k+1]==l){(sl[2*k]?kn:kd)=k;k++;}
      // weights and orthonormal mode of the direction
      vector<D> W(NU),E1(NU);D s0=0,s1=0,s2=0;for(int i=0;i<NU;i++){D u=u0+hu*(i+.5)/NU,t=tan(u);W[i]=min(1.,max(0.,t*t/ds-l));s0+=W[i];s1+=W[i]*(i+.5)/NU;}if(s0<=0){for(int z:{kd,kn})if(z>=0)memset(out+(size_t)z*FN*na,0,sizeof(float)*FN*na);continue;}
      D mu=s1/s0;for(int i=0;i<NU;i++)s2+=W[i]*pow((i+.5)/NU-mu,2);D sd=sqrt(s2/s0);for(int i=0;i<NU;i++){E1[i]=sd>1e-12?((i+.5)/NU-mu)/sd:0;W[i]/=s0;}
      D sv=0;for(int j=0;j<NV;j++)sv+=pow((j+.5)/NV-.5,2);sv=sqrt(sv/NV);if(sv<1e-12)sv=1;
      vector<vector<double>> S[2];for(int t=0;t<2;t++)S[t].assign((PR+1)*3,vector<double>(n4,0.));
      for(int p=0;p<=PR;p++){D r=a+(b-a)*p/PR;for(int i=0;i<NU;i++){if(W[i]<=0)continue;D u=u0+hu*(i+.5)/NU,cu=cos(u),su=sin(u),w=min(1.,max(0.,tan(u)*tan(u)/ds-l));if(kd>=0)unc(dk,r,1,cu,su,n4,M[i]);
          for(int j=0;j<NV;j++){unc(dk,r,sqrt(1+ds*(l+w*(j+.5)/NV)),cu,su,n4,N);D ww=W[i]/NV,e2=((j+.5)/NV-.5)/sv;for(int t=0;t<2;t++){if((t?kn:kd)<0)continue;double*A=S[t][3*p].data(),*B=S[t][3*p+1].data(),*C=S[t][3*p+2].data();const float*m=M[i].data(),*n=N.data();D x1=ww*E1[i],x2=ww*e2;
              if(t)for(int z=0;z<n4;z++){A[z]+=ww*n[z];B[z]+=x1*n[z];C[z]+=x2*n[z];}else for(int z=0;z<n4;z++){double v=m[z]-n[z];if(v<0)v=0;A[z]+=ww*v;B[z]+=x1*v;C[z]+=x2*v;}}}}}
      for(int t=0;t<2;t++){int K=t?kn:kd;if(K<0)continue;float*o=out+(size_t)K*FN*na;auto F=[&](int f,int i)->float&{return o[(size_t)f*na+i];};for(size_t z=0;z<(size_t)FN*na;z++)o[z]=0;
        auto q=[&](int p,int m,int i,int s){const vector<double>&v=S[t][3*p+m];double x=0;for(int c=0;c<4;c++)x+=v[(4*i+s+c)%n4];return x/4;};vector<D> cum(PR+1,0.);
        for(int i=0;i<na;i++){int ip=(i+1)%na;D lo=0,hi=0,cl=0,ch=0;
          for(int m=0;m<3;m++){F(2*m,i)=q(0,m,i,0);F(2*m+1,i)=q(PR,m,i,0);}
          for(int p=0;p<=PR;p++){D z=(D)p/PR,m0=q(p,0,i,0),m1=q(p,0,ip,0),x0=q(p,1,i,0),x1=q(p,1,ip,0),y0=q(p,2,i,0),y1=q(p,2,ip,0);cum[p]+=m0-(1-z)*F(0,i)-z*F(1,i);cl=min(cl,cum[p]);ch=max(ch,cum[p]);
            F(6,i)=max(F(6,i),(float)fabs(x0-(1-z)*F(2,i)-z*F(3,i)));F(7,i)=max(F(7,i),(float)fabs(y0-(1-z)*F(4,i)-z*F(5,i)));D part=0;
            for(int s=0;s<=4;s++){D m=q(p,0,i,s),x=q(p,1,i,s),y=q(p,2,i,s),v=max(0.,m*(1-m)),d=s/4.;float r0=sqrt(v),r1=sqrt(max(0.,v-x*x)),r2=sqrt(max(0.,v-x*x-y*y));if(s==0){F(8,i)=max(F(8,i),r0);F(9,i)=max(F(9,i),r1);F(10,i)=max(F(10,i),r2);}
              F(11,i)=max(F(11,i),r0);F(12,i)=max(F(12,i),r1);F(13,i)=max(F(13,i),r2);D e=part/4-d*m0;lo=min(lo,e);hi=max(hi,e);if(s<4)part+=S[t][3*p][4*i+s];
              F(16,i)=max(F(16,i),(float)fabs(x-(1-d)*x0-d*x1));F(17,i)=max(F(17,i),(float)fabs(y-(1-d)*y0-d*y1));}}
          F(14,i)=lo;F(15,i)=hi;bool z=true;for(int p=0;p<=PR&&z;p++){D w=(D)p/PR;for(int c:{i,ip})z=z&&fabs(q(p,0,c,0)-(1-w)*q(0,0,c,0)-w*q(PR,0,c,0))<1e-6;}if(z||i==na-1){F(20,i)=max(ch,-cl);for(D&x:cum)x=0;cl=ch=0;}F(18,i)=cl;F(19,i)=ch;}}
    }}}
