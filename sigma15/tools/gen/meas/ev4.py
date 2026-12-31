"""ev4.py TAG ... : Lean against T of g3 (without expected losses) and KEEP-T (with them), per pair (V=1) and per class and level"""
import sys; sys.path[:0]=['/tmp/sigma15-native/gen']; from cmpb import *; import collections
d=torch.load('box/tab/g3/T.pt',weights_only=False,mmap=True); NS=np.asarray(d['NS'],float); lin=lambda v:(v[...,1:]+v[...,:-1])/2; EX={'DC':(.1,0),'CC':(.05,0),'CB':(.2,0),'BB':(.15,0),'BA':(.1,0),'CA':(.25,.009),'AA':(.2,0),'A0':(.5,0),'DD':(0,0),'DE':(0,0)}; A=collections.defaultdict(list); bad=[]
def table(i,j,X,Y):
    pos=lambda i,x:float(np.clip((x-NS[i])/(NS[i+1]-NS[i]),0,1)); T=d['TT'][i:i+2,j:j+2].numpy().astype(float); px=[pos(i,v) for v in X]; py=[pos(j,v) for v in Y]; m=int(d['SM'][i,j]); R=d['Z'][i,j].numpy().astype(float)
    if m>1: lo=lambda p:range(int(np.clip(np.floor(p[0]*m+1e-4),0,m-1)),int(np.clip(np.ceil(p[1]*m-1e-4),1,m))); R=np.min([d['SZ'][int(d['SX'][i,j])+a*m+b].numpy() for a in lo(px) for b in lo(py)],0).astype(float)
    return lin(np.stack([[(1-x)*(1-y)*T[0,0]+x*(1-y)*T[1,0]+(1-x)*y*T[0,1]+x*y*T[1,1] for y in py] for x in px]))+R
for tag in sys.argv[1:]:
    S=pickle.load(open(G_+tag+'.pkl','rb'))
    for z,h,t in read(tag):
        s=S[int(z[0])]
        if t is None: bad.append((s['key'],s['kind'],*s['X'],*s['Y'],h[1:])); continue
        n=2**int(z[4]); u=60000.*int(z[7])/2**60/(n*int(z[6])**2); t=t.reshape(2,2,n)*u; c=np.array([float(h[8])*u,float(h[9])*u]); L=np.minimum(lin(up2(t,n)),c[:,None,None]); e=(L-table(s['i'],s['j'],s['X'],s['Y'])).max((0,1)); x=EX[s['c']]; x=x[0]+x[1]*NS[s['i']]; r=(e.mean(),np.maximum(e,0).mean(),e.max(),np.maximum(e-x,0).mean(),e.max()-x,(e-x>.005).mean(),x,sum(int(q) for q in h[3:6])/1e6); A[s['key']].append(r)
        if h[2]!='true': bad.append((s['key'],s['kind'],*s['X'],*s['Y'],'RANGE'))
        if os.environ.get('V'): print('%-4s %-6s r %-9.6g s %-9.6g | L - T0 mean %6.2f max %5.2f | above T0 %.2f | above KEEP-T (%.2f): mean %.3f max %5.2f share %.2f | %.0f s'%(s['key'],s['kind'],s['X'][0],s['Y'][0],r[0],r[2],r[1],x,r[3],r[4],r[5],r[7]))
print('class  n | L - T0: mean, worst mean, worst max | above T0: mean, worst | above KEEP-T: mean, worst mean, worst max')
for k in sorted(A): v=np.array(A[k]); print('%s %2d | %6.2f %6.2f %6.2f | %.2f %.2f | (%.2f) %.3f %.3f %.2f'%(k,len(v),v[:,0].mean(),v[:,0].max(),v[:,2].max(),v[:,1].mean(),v[:,1].max(),v[:,6].max(),v[:,3].mean(),v[:,3].max(),v[:,4].max()))
for b in bad: print('BAD',*b)
