// modes.cpp (first part as proto.cpp) : prototype of a better pair bound by plain sampling (directions, levels, distances); not a sound program, only to measure losses.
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
// modes: per string and tile, for H half shifts of the tile: 1, phi (linear in the angle inside the tile), direction, level.
// out fields: [k = 0..3] coefficient of mode k at shift 0, middle of the cell; [4..7] largest deviation over the cell; 8 sup of sd without modes; 9 sup of residual sd (modes phi, dir, level); 10 residual without phi only (dir, level); 11 residual with phi only;
// then for h < H: 12 + 12 h + the same twelve for the tile shifted by delta in [h, h+1]/H (value at the middle)
static const int SB=8;
extern "C" void modes(D a,D b,int nu,int ns,int na,int nstr,const int*sl,const int*of,int PR,int NU,int NV,int H,float*out,int th){
  int LR=(int)ceil((b+2.4)/S3)+1;vector<Dk> dk;for(int j=-LR;j<=LR;j++)for(int i=-2*LR;i<=2*LR;i++){D x=2*i+(j&1),y=j*S3,q=hypot(x,y);if(q>a-2.4&&q<b+2.4)dk.push_back({x,y});}
  D ds=1./36/ns;int nf=SB*na,FM=12+12*H;
  #pragma omp parallel for schedule(dynamic) num_threads(th)
  for(int bi=0;bi<nu;bi++){vector<vector<float>> M(NU);vector<float> N;D u0=M_PI/6*bi/nu,hu=M_PI/6/nu;int k0=of[bi],k1=of[bi+1];
    for(int k=k0;k<k1;){int l=sl[2*k+1];int kd=-1,kn=-1;while(k<k1&&sl[2*k+1]==l){(sl[2*k]?kn:kd)=k;k++;}
      vector<D> W(NU),E1(NU);D s0=0,s1=0,s2=0;for(int i=0;i<NU;i++){D u=u0+hu*(i+.5)/NU,t=tan(u);W[i]=min(1.,max(0.,t*t/ds-l));s0+=W[i];s1+=W[i]*(i+.5)/NU;}for(int z:{kd,kn})if(z>=0)memset(out+(size_t)z*FM*na,0,sizeof(float)*FM*na);if(s0<=0)continue;
      D mu=s1/s0;for(int i=0;i<NU;i++)s2+=W[i]*pow((i+.5)/NU-mu,2);D sd=sqrt(s2/s0);for(int i=0;i<NU;i++){E1[i]=sd>1e-12?((i+.5)/NU-mu)/sd:0;W[i]/=s0;}D sv=0;for(int j=0;j<NV;j++)sv+=pow((j+.5)/NV-.5,2);sv=sqrt(sv/NV);
      vector<vector<double>> S[2];for(int t=0;t<2;t++)S[t].assign((PR+1)*3,vector<double>(nf,0.));
      for(int p=0;p<=PR;p++){D r=PR?a+(b-a)*p/PR:(a+b)/2;for(int i=0;i<NU;i++){if(W[i]<=0)continue;D u=u0+hu*(i+.5)/NU,cu=cos(u),su=sin(u),w=min(1.,max(0.,tan(u)*tan(u)/ds-l));if(kd>=0)unc(dk,r,1,cu,su,nf,M[i]);
          for(int j=0;j<NV;j++){unc(dk,r,sqrt(1+ds*(l+w*(j+.5)/NV)),cu,su,nf,N);D ww=W[i]/NV,e2=((j+.5)/NV-.5)/sv;for(int t=0;t<2;t++){if((t?kn:kd)<0)continue;double*A=S[t][3*p].data(),*B=S[t][3*p+1].data(),*C=S[t][3*p+2].data();for(int z=0;z<nf;z++){double v=t?N[z]:max(0.f,M[i][z]-N[z]);A[z]+=ww*v;B[z]+=ww*E1[i]*v;C[z]+=ww*e2*v;}}}}}
      for(int t=0;t<2;t++){int K=t?kn:kd;if(K<0)continue;float*o=out+(size_t)K*FM*na;auto F=[&](int f,int i)->float&{return o[(size_t)f*na+i];};
        auto get=[&](int p,int i,int s,D*c){for(int k=0;k<4;k++)c[k]=0;for(int z=0;z<SB;z++){int q=(SB*i+s+z)%nf;D A=S[t][3*p][q];c[0]+=A/SB;c[1]+=A/SB*sqrt(12.)*((z+.5)/SB-.5);c[2]+=S[t][3*p+1][q]/SB;c[3]+=S[t][3*p+2][q]/SB;}};
        for(int i=0;i<na;i++)for(int h=-1;h<H;h++){int s0_=h<0?0:SB*h/H,s1_=h<0?0:SB*(h+1)/H,o0=h<0?0:12+12*h;D md[4]={0,0,0,0},c[4];int cnt=0;D lo[4]={9,9,9,9},hi[4]={-9,-9,-9,-9};
          for(int p=0;p<=PR;p++)for(int s=s0_;s<=s1_;s++){get(p,i,s,c);for(int k=0;k<4;k++)lo[k]=min(lo[k],c[k]),hi[k]=max(hi[k],c[k]);D v=max(0.,c[0]*(1-c[0])),f2=c[1]*c[1],g2=c[2]*c[2]+c[3]*c[3];auto mx=[&](int f,D x){F(o0+f,i)=max(F(o0+f,i),(float)sqrt(max(0.,x)));};mx(8,v);mx(9,v-f2-g2);mx(10,v-g2);mx(11,v-f2);cnt++;}
          for(int k=0;k<4;k++)F(o0+k,i)=(lo[k]+hi[k])/2,F(o0+4+k,i)=(hi[k]-lo[k])/2;(void)md;}}
    }}}
