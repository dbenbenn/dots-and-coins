"""strone.py r_center r f n nu b ns l i(0 D,1 N) : worst partial sum excess of one string for growing resolution of the reference"""
import sys; A=sys.argv; sys.argv=['x','0','0']; exec(open('exact/strtest.py').read().split("bad={")[0]); rc,x,f=map(float,A[1:4]); n,nu,b,ns,l,i=map(int,A[4:10]); cr=cell(rc,f*h0(rc)); p=(x-cr[0])/(cr[1]-cr[0]); u0,u1=np.pi/6*b/nu,np.pi/6*(b+1)/nu
for tol in (1e-3,1e-4):
    LIB.settol(d(tol)); X,wt=strings(cr,u0,u1,n,ns=ns,K=(1,1),P=PN,DM=6 if tol==1e-3 else 8); g=lambda s:X[s][i][l].numpy().astype(float)
    for N in ((48,32),(96,64),(192,128),(384,256)):
        t=digits(x,u0,u1,l,1/36/ns,n,*N)[1-i]; e=t-(1-p)*g('m0')-p*g('m1'); dl,rs=g('dl'),g('rs'); E=np.r_[0,np.cumsum(e)]; R=np.r_[0,np.cumsum(rs)]; D=np.r_[dl[-1],dl]; s=-1e9
        for sg in (1,-1):
            a=sg*E-R-D; m=np.maximum.accumulate(-sg*E+R-D); k=(a[1:]+m[:-1]).argmax()
            if (a[1:]+m[:-1])[k]>s: s=(a[1:]+m[:-1])[k]; at=(k,sg)
        k=at[0]; print('tol %g N %s: excess %.4f at tile %d sign %d; e there %s dl %s rs %s; total sum e %.4f, total rs %.4f'%(tol,N,s,k,at[1],e[k-2:k+3].round(4),dl[k-2:k+3].round(4),rs[k-2:k+3].round(4),E[-1],R[-1]))
