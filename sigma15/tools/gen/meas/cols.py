"""cols.py CLASS TAG[:options] ... : cols/CLASS.npz, the measured pairs of the class in the samples TAG (of go4.py or var.py; from var.py only the option string named, default all).
Arrays (one row per T cell pair and part that a measured C cell pair meets):
 ij (n,2) T cells i >= j (r, s); part (n) = a*m + b, a the part of r, b of s, m (n) = SM[i,j]; d (n,1024) = Lean - T0, T0 = g3/T.pt (without the expected losses), mean of the two ends of an angle step, largest corner of the cell; z (n,1024) = Lean - bilinear part, i.e. the raise needed; cells (n) = how many C cell pairs were measured in this part (d is the largest of them, NOT of all C cells of the part); level (n), kind (n) how the pair was chosen; X, Y (n,2) hull of the measured cells"""
import sys; sys.path[:0]=['/tmp/sigma15-native/gen']; from cmpb import *
d=torch.load('box/tab/g3/T.pt',weights_only=False,mmap=True); NS=np.asarray(d['NS'],float); lin=lambda v:(v[...,1:]+v[...,:-1])/2; R={}; cl=sys.argv[1]
def rows(i,j,X,Y):
    pos=lambda i,x:float(np.clip((x-NS[i])/(NS[i+1]-NS[i]),0,1)); T=d['TT'][i:i+2,j:j+2].numpy().astype(float); px=[pos(i,v) for v in X]; py=[pos(j,v) for v in Y]; m=int(d['SM'][i,j]); m=max(m,1); bl=lin(np.stack([[(1-x)*(1-y)*T[0,0]+x*(1-y)*T[1,0]+(1-x)*y*T[0,1]+x*y*T[1,1] for y in py] for x in px]))
    lo=lambda p:range(int(np.clip(np.floor(p[0]*m+1e-4),0,m-1)),int(np.clip(np.ceil(p[1]*m-1e-4),1,m))); return m,bl,[(a*m+b,(d['SZ'][int(d['SX'][i,j])+a*m+b] if m>1 else d['Z'][i,j]).numpy().astype(float)) for a in lo(px) for b in lo(py)]
for a in sys.argv[2:]:
    tag,_,op=a.partition(':'); S=pickle.load(open(G_+tag+'.pkl','rb'))
    for z,h,t in read(tag):
        s=S[int(z[0])]
        if s['c']!=cl or t is None or h[2]!='true' or (op and not s['key'].endswith(' '+op)): continue
        n=2**int(z[4]); u=60000.*int(z[7])/2**60/(n*int(z[6])**2); t=t.reshape(2,2,n)*u; c=np.array([float(h[8])*u,float(h[9])*u]); L=np.minimum(lin(up2(t,n)),c[:,None,None]); m,bl,ps=rows(s['i'],s['j'],s['X'],s['Y']); e=(L-bl).max((0,1))
        for p,r in ps:
            k=(s['i'],s['j'],p); o=R.get(k)
            if o is None: R[k]=dict(m=m,z=e,R=r,n=1,l=s['l'],k=s['kind'],X=list(s['X']),Y=list(s['Y']))
            else: o['z']=np.maximum(o['z'],e); o['n']+=1; o['X']=[min(o['X'][0],s['X'][0]),max(o['X'][1],s['X'][1])]; o['Y']=[min(o['Y'][0],s['Y'][0]),max(o['Y'][1],s['Y'][1])]
K=sorted(R); v=[R[k] for k in K]; D=np.array([o['z']-o['R'] for o in v]); F='lean/native/store/cols/%s.npz'%cl
np.savez_compressed(F[:-4]+'.tmp.npz',ij=np.array([k[:2] for k in K]),part=np.array([k[2] for k in K]),m=np.array([o['m'] for o in v]),d=D.astype(np.float32),z=np.array([o['z'] for o in v]).astype(np.float32),cells=np.array([o['n'] for o in v]),level=np.array([o['l'] for o in v]),kind=np.array([o['k'] for o in v]),X=np.array([o['X'] for o in v]),Y=np.array([o['Y'] for o in v])); os.replace(F[:-4]+'.tmp.npz',F); print(cl,len(K),'rows, mean of d %.2f, largest mean %.2f'%(D.mean(),D.mean(1).max()))
