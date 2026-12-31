"""dcmp.py r,s n nu ns f uh sr : loss by term for products with D and without: this folder's bound, and the Lean checker's rule as is / with the one-sided covariance of positive products"""
import sys,os; ar=sys.argv[:]; sys.path[:0]=['box/tab','exact/int']; sys.argv=['x']; from gram import *; import loss2 as Q, files as F; from concurrent.futures import ProcessPoolExecutor
def w3(h): h=np.clip(h,0,1); t=np.minimum(h,.75); return t**.75*(1-t)**.25
if __name__=='__main__':
    PO=ProcessPoolExecutor(4); torch.set_num_threads(4); r,s=map(float,ar[1].split(',')); n,nu,ns=map(int,ar[2:5]); f=float(ar[5]); uh,sr=map(int,ar[6:8]); R=Q.bins2(nu,ns,sr,uh); Kn,_=F.rule(); X,Y=[Q.strings(PO,Q.cell(x,f),n,R,ns,3)[0] for x in (r,s)]
    sh=lambda t,p:{q:round(float(v),2) for q,v in t.items() if (q[0]=='D')==p}
    print('checker, with D',sh(Q.loss(X,Y,R,ns,Kn),1),'without',sh(Q.loss(X,Y,R,ns,Kn),0)); f0=Q.fac; T=Q.loss(X,Y,R,ns,Kn)
    U=lambda v:np.roll(v,-1)
    def f2(z): o=f0(z); m0,m1,dl,rs=z; sp=dl+np.roll(dl,1)+rs; hi=np.minimum(1,np.maximum(m0,m1)+sp); o['w']=w3(hi); o['wt']=w3(np.minimum(1,hi+U(hi))); return o
    Q.fac=f2; print('one-sided covariance for D: Dcov %.2f'%Q.loss(X,Y,R,ns,Kn)['Dcov'],flush=True)
    def f3(z): o=f2(z); hi=np.maximum(z[0],z[1]); o['wt']=w3(np.maximum(hi,U(hi))); return o
    Q.fac=f3; print('  and the turned partner without the sum of two tiles: Dcov %.2f'%Q.loss(X,Y,R,ns,Kn)['Dcov'],flush=True)
    c=[(x-h0(x)*f/2,x+h0(x)*f/2) for x in (r,s)]; Z=Strings(c,n,nu,ns,0,P=4,DM=6); fl={p:{} for p in (0,1)}
    for b in range(nu):
        sl=Z.sl[b]; W=Z.W[b]; A,B=[np.asarray(Z.m[i,Z.of[b]:Z.of[b+1]])/256. for i in (0,1)]
        for x in range(len(sl)):
            for y in range(len(sl)):
                if sl[x,1]!=sl[y,1]: continue
                k=abs(W[x]*KM[sl[x,1]//ns,sl[x,0],sl[y,0]]); N=sl[x,0] and sl[y,0]; d=fl[int(not N)]; m=lambda u,v:k*A[x,u].mean()*B[y,v].mean()
                for q,v in dict(cov=m(7,10) if N else m(8,11),dist=m(2,3),rest=m(5,6)+m(6,5),angle_gr_va=m(4,9),angle_gr_dl=m(4,2)).items(): d[q]=d.get(q,0)+v
    print('box/tab, with D',{q:round(v,2) for q,v in fl[1].items()},'without',{q:round(v,2) for q,v in fl[0].items()})
    D=[i for i in Z.sl[0][:,0]]; a=[np.asarray(Z.m[0,Z.of[b]:Z.of[b+1]])[Z.sl[b][:,0]==0]/256. for b in range(nu)]; print('mean over the strings D: box/tab m0 %.4f gr %.4f va %.4f'%tuple(np.mean(np.concatenate([q[:,k] for q in a])) for k in (0,4,9)),' checker m0 %.4f gr %.4f va %.4f'%tuple(np.mean([f0(v)[k].mean() if k else v[0].mean() for q,v in X.items() if len(q)==3]) for k in (0,'gr','va')))
