"""tstr2.py N "na,nu,ns" F [DM P TOL] : every claim of the strings of strs2.cpp by itself, at random distances inside random cells, against digits sampled with 160 x 24 points per piece (proto.cpp):
partial sums (dl, released rs), e(delta) at the quarters, steps of the true digits, sd (w), sd of the shifted tile (wy). Prints the largest excess over the claim and the largest ratio."""
import sys,os; A=sys.argv[:]; na,nu,ns=eval(A[2]); F0=float(A[3]); DM,PN,TOL=(int(A[4]),int(A[5]),A[6]) if len(A)>4 else (6,8,'1e-3'); os.environ['TOL']=TOL; sys.argv=['x','box/tab/g1/r1.hard.npz','1',str((F0,na,nu,ns)),'A']; exec(open('box/tab/proto.py').read().split("if __name__")[0]); import gram2
rng=np.random.default_rng(int(os.environ.get('SEED','0'))); XS=[3.4641,2.002,1.7,4.1,.6,5.2,2.9,.15,7.1,1.05,.02,9.0]; XS=[x if i<len(XS) else float(np.exp(rng.uniform(np.log(.02),np.log(12)))) for i,x in enumerate(XS[:int(A[1])]+[0]*max(0,int(A[1])-len(XS)))]; res={}
def rec(k,ex,w): res[k]=max(res.get(k,(-1e9,)),(float(ex),)+w)
for x in XS:
    c=cell(x,h0(x)*F0); Z=gram2.Strings([c],na,nu,ns,0,P=PN,DM=DM); m=torch.from_numpy(np.array(Z.m[0]).astype(np.float32))/2**Z.Q; big=torch.tensor(W)>1e-3*W.max()
    for t in rng.uniform(0,1,2):
        r=c[0]+t*(c[1]-c[0]); T=strings((r,r),160,24,1); D=T[:,0]; L=(1-t)*m[:,0]+t*m[:,1]; e=(D-L).double()
        # partial sums from every tile on: deviation of the cumulative sums, with the released jumps rs subtracted as they come
        for k in range(len(m)):
            if not big[k]: continue
            s0=int(m[k,2].argmin())+1; cu=torch.cumsum(e[k].roll(-s0),0); rs=torch.cumsum(m[k,5].double().roll(-s0),0); ex=(cu.abs()-m[k,2].roll(-s0)-rs-float(m[k,2].min())).max(); rec('partial sums',ex,(round(x,3),k,SL[k].tolist()))
        rec('e low',((m[:,12]-m[:,9])-T[:,14])[big].max(),(round(x,3),)); rec('e high',(T[:,15]-(m[:,12]+m[:,9]))[big].max(),(round(x,3),)); rec('step',((D.roll(-1,-1)-D).abs()-m[:,4])[big].max(),(round(x,3),)); rec('w',(T[:,8]-m[:,7])[big].max(),(round(x,3),)); rec('wy',(T[:,11]-m[:,10])[big].max(),(round(x,3),)); rec('up',(D-m[:,6])[big].max(),(round(x,3),))
print((na,nu,ns,F0,DM,PN,TOL),{k:(round(v[0],4),)+v[1:] for k,v in res.items()},flush=True)
