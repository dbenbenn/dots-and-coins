"""ev6.py TAG[:option] ... : Lean against T0 = g3/T.pt and T1 = STATE/T.pt (default box/tab/g5, with the expected losses): per class and level; V=1 per pair; NEAR=1 the angle steps near 0"""
import sys; sys.path[:0]=['/tmp/sigma15-native/gen']; from cmpb import *; import collections
d=torch.load('box/tab/g3/T.pt',weights_only=False,mmap=True); d1=torch.load(os.environ.get('STATE','box/tab/g5')+'/T.pt',weights_only=False,mmap=True); NS=np.asarray(d['NS'],float); assert np.allclose(NS,np.asarray(d1['NS'],float)); lin=lambda v:(v[...,1:]+v[...,:-1])/2; A=collections.defaultdict(list); bad=[]
def table(d,i,j,X,Y):
    pos=lambda i,x:float(np.clip((x-NS[i])/(NS[i+1]-NS[i]),0,1)); T=d['TT'][i:i+2,j:j+2].numpy().astype(float); px=[pos(i,v) for v in X]; py=[pos(j,v) for v in Y]; m=int(d['SM'][i,j]); R=d['Z'][i,j].numpy().astype(float)
    if m>1: lo=lambda p:range(int(np.clip(np.floor(p[0]*m+1e-4),0,m-1)),int(np.clip(np.ceil(p[1]*m-1e-4),1,m))); R=np.min([d['SZ'][int(d['SX'][i,j])+a*m+b].numpy() for a in lo(px) for b in lo(py)],0).astype(float)
    return lin(np.stack([[(1-x)*(1-y)*T[0,0]+x*(1-y)*T[1,0]+(1-x)*y*T[0,1]+x*y*T[1,1] for y in py] for x in px]))+R
B=[0,1,2,4,8,16,32,64,1024]
if __name__=='__main__':
    for tag in sys.argv[1:]:
        tag,_,op=tag.partition(':'); S=pickle.load(open(G_+tag+'.pkl','rb'))
        for z,h,t in read(tag):
            s=S[int(z[0])]
            if op and not s['key'].endswith(' '+op): continue
            if t is None: bad.append((s['key'],s['kind'],*s['X'],*s['Y'],h[1:])); continue
            if h[2]!='true': bad.append((s['key'],s['kind'],*s['X'],*s['Y'],'RANGE'))
            n=2**int(z[4]); u=60000.*int(z[7])/2**60/(n*int(z[6])**2); t=t.reshape(2,2,n)*u; c=np.array([float(h[8])*u,float(h[9])*u]); L=np.minimum(lin(up2(t,n)),c[:,None,None]); T0,T1=[table(x,s['i'],s['j'],s['X'],s['Y']) for x in (d,d1)]; e=(L-T0).max((0,1)); f=(L-T1).max((0,1)); A[s['key'].split('#')[0]].append((e.mean(),e.max(),(T1-T0).mean(),np.maximum(f,0).mean(),f.max(),(f>.005).mean()))
            if os.environ.get('V'): print('%-5s %-5s r %-9.7g s %-9.7g | L - T0 mean %5.2f max %5.2f | above T1 mean %.3f max %5.2f share %.2f'%(s['key'],s['kind'],s['X'][0],s['Y'][0],e.mean(),e.max(),np.maximum(f,0).mean(),f.max(),(f>.005).mean())+(' | L - T0 at steps '+' '.join('%.2f'%e[a:b].max() for a,b in zip(B[:-1],B[1:])) if os.environ.get('NEAR') else ''),'| dl %.3f %.3f'%(float(h[11]),float(h[15])))
    print('set, pairs | expected loss T1 - T0 | L - T0: mean, worst mean, worst angle | above T1: mean, worst mean, worst angle')
    for k in sorted(A): v=np.array(A[k]); print('%-4s %3d | %.2f | %5.2f %5.2f %5.2f | %.3f %.3f %5.2f'%(k,len(v),v[:,2].mean(),v[:,0].mean(),v[:,0].max(),v[:,1].max(),v[:,3].mean(),v[:,3].max(),v[:,4].max()))
    for b in bad: print('BAD',*b)
