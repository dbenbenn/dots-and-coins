import re
s=open('box/thin.cpp').read()
a=s.index('bool rngs('); b=s.index('int wt1(')
s=s[:a]+'''// exact range of b (increasing in a and phi, convex in c) and of psi = angle between a and b, in grid steps [w0, w1]
bool rngs(const TB&q,D&b0,D&b1,int&w0,int&w1){D k0=cosT(q.t0),k1=cosT(q.t1),cm=min(q.c1,max(q.c0,q.a0*k0));auto B=[](D a,D c,D k){return sqrt(max(0.,a*a+c*c-2*a*c*k));};
  b0=max(B(q.a0,cm,k0),q.c0);b1=min(q.a1,max(B(q.a1,q.c0,k1),B(q.a1,q.c1,k1)));if(b0>b1+1e-13)return false;b1=max(b0,b1);
  // tan psi = c sin phi / (a - c cos phi); increasing in c, decreasing in a; sin psi = c sin phi / b
  D p1=min(M_PI/3,min(asin(min(1.,q.c1*sinT(q.t1)/max(b0,1e-12))),1e9)),p0=asin(min(1.,q.c0*sinT(q.t0)/max(b1,1e-12)));w0=(int)floor(p0/M_PI*NTH);w1=min(NTH,(int)ceil(p1/M_PI*NTH));w0=min(w0,w1);return true;}
'''+s[b:]
s=s.replace('D b0,b1,psi;int w;rngs(q,b0,b1,w,psi);int i,j;','D b0,b1;int w0,w1;if(!rngs(q,b0,b1,w0,w1))return -1e9;int i,j;int w=w1-w0;')
s=s.replace('0,min(NTH,w))','w0,w1)').replace('NTH-tm-w/2','max(0,NTH-tm-(w0+w1)/2)').replace('max(0,NTH-q.t0-s)','max(0,NTH-q.t0-w0-s)').replace('max(0,NTH-q.t1-w),NTH-q.t0)','max(0,NTH-q.t1-w1),NTH-q.t0-w0)')
s=s.replace('bool good(TB&q){','bool good(TB&q){q.c1=min(q.c1,q.a1/RT);if(q.c1<q.c0||(q.c0>0&&q.c1<=q.c0))return false;')
open('box/thin.cpp','w').write(s)
t=open('box/testthin.py').read().replace('4.2*c','RT*c').replace('rng=np','import os; RT=float(os.environ.get("RT","4"));rng=np',1).replace('k=b<=a;','k=(b<=a)&(b>=c);'); open('box/testthin.py','w').write(t)
