"""stab.py : S for the training and the branch and bound from Lean's values at every 16th cell (lean/native/one/S.csv, all losses included) and quadrature near kinks (sref.txt).
load() -> r, v with v linear between the r, in units of -Sterm; constant below c0. Between two sampled cells: the chord + al * the larger deviation of the
two neighbors from the chord of theirs (upwards only); where both ends of a gap and points inside it have quadrature values: quadrature + loss, linear between the losses at the ends."""
import numpy as np,os
H=os.path.dirname(os.path.abspath(__file__)); F=H+'/../../lean/native/one/S.csv'
def load(al=.5,quad=True,c0=.001):          # c0 = first node of the tables: S is constant up to it
    a=np.loadtxt(F,delimiter=','); a=a[np.argsort(a[:,0])]; u=2.**-25; c,h,v,d=a[:,0]*u,a[:,1]*u,a[:,2],a[:,3]
    k=np.arange(1,len(c)-1); e=np.zeros(len(c)); e[k]=abs(v[k]-(v[k-1]+(v[k+1]-v[k-1])*(c[k]-c[k-1])/(c[k+1]-c[k-1])))
    g=np.minimum(np.maximum(e[:-1],e[1:]),3)*al; l,r=c[:-1]+h[:-1],c[1:]-h[1:]; vl,vr=v[:-1]+d[:-1],v[1:]-d[1:]; w=r-l; gap=w>1e-9
    q=np.array([[float(x) for x in t.split()] for t in open(H+'/sref.txt') if len(t.split())==2]); _,i=np.unique(q[:,0].round(8),return_index=True); q=q[i]
    xs=[c-h,c,c+h]; ys=[v-d,v,v+d]; J=np.searchsorted(q[:,0],c-1e-7); use=np.zeros(len(w),bool)
    at=(J<len(q)); at[at]=abs(q[J[at],0]-c[at])<1e-7
    if quad:
        for i in np.flatnonzero(gap&at[:-1]&at[1:]):
            p=q[J[i]+1:J[i+1]]
            if len(p)<3: continue
            use[i]=True; L0,L1=v[i]-q[J[i],1],v[i+1]-q[J[i+1],1]; p=p[(p[:,0]>l[i])&(p[:,0]<r[i])]; xs.append(p[:,0]); ys.append(p[:,1]+L0+(L1-L0)*(p[:,0]-c[i])/(c[i+1]-c[i]))
    m=gap&~use
    for t in (.05,.95): xs.append((l+t*w)[m]); ys.append((vl+t*(vr-vl)+g)[m])
    x=np.concatenate(xs); y=np.concatenate(ys); x,i=np.unique(x,return_index=True); y=y[i]; s=x>c0; y0=max(np.interp(c0,x,y),y[~s].max()) if c0>.0009 else np.interp(c0,x,y)+float(os.environ.get('S0','.1'))          # c0 < .0009: ASSUMES that Lean's S on (0, c0] is at most its value at c0 + S0 (asked of sigma15-native, 28 December; S.csv has -303.67 there)
    load.info='%d gaps, %d with quadrature'%(gap.sum(),use.sum()); return np.r_[0,c0,x[s]],np.r_[y0,y0,y[s]]
if __name__=='__main__':
    s=np.array([[float(x) for x in t.split()] for t in open(H+'/sref.txt') if len(t.split())==2]); s=s[np.argsort(s[:,0])]
    for Q in (False,True):
        x,y=load(quad=Q); print(load.info,'points',len(x),'value at .001 %.3f'%y[0]); e=np.interp(s[:,0],x,y)-s[:,1]
        print(' least',[(round(s[i,0],5),round(e[i],3)) for i in np.argsort(e)[:6]],'\n largest',[(round(s[i,0],5),round(e[i],3)) for i in np.argsort(-e)[:6]])
        for lo,hi in ((0,.1),(.1,1.9),(1.9,2.1),(2.1,10),(10,30),(30,57)): m=(s[:,0]>=lo)&(s[:,0]<hi); print('  %g-%g: %d points, mean %.3f, median %.3f, largest %.3f'%(lo,hi,m.sum(),e[m].mean(),np.median(e[m]),e[m].max()))
