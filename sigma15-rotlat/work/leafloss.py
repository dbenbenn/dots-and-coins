"""leafloss.py CERT.pt WM.txt [add] : leaves of Lean's near check (WhereM, threshold lowered by the margin): value of the leaf against the certificate's value at its worst point (corners, middle). add: the worst points of the leaves enter the pool /tmp/rl15/all.npz with the loss of the leaf added (cap 4)"""
import sys,os; CE,WM,*O=sys.argv[1:]; os.environ.update(NODES='old',SLOSS='.5',TH='4'); sys.argv=['x','box/tab/g41/T.pt',CE,'0','x']; exec(open('box/train2.py').read().split("if __name__=='__main__'")[0])
s=open('rotlat/ft.py').read(); START=CE; q_=s.split('\n'); exec('\n'.join([q_[5],q_[6],q_[8],q_[9]])); exec(s[s.index('class Near:'):s.index('# one-partner data')])
R_=np.array([list(map(int,l.split()[1:])) for l in open(WM) if l[0]=='L'],float); e=R_[:,0]/2**40; b=R_[:,1:]/2**40; Q,M,f=forms(L.detach()); P=[]; best=np.full(len(e),-99.); pt=np.zeros((len(e),3)); ln_=np.zeros(len(e),np.float32)
for k in range(9):
    u=np.array([k>>2&1,k>>1&1,k&1]) if k<8 else .5; x=b[:,[0,2,4]]+(b[:,[1,3,5]]-b[:,[0,2,4]])*u; x=np.sort(x,1)[:,::-1].copy(); x[:,0]=np.minimum(x[:,0],x[:,1]+x[:,2]-1e-9); m=np.flatnonzero((x[:,0]>=x[:,1])&(x[:,0]<=56)); R=torch.tensor(np.round(x[m],7)); g=ok(R).numpy(); R=R[g]; m=m[g]
    with torch.no_grad(): l=torch.cat([lin(R[j:j+100000]) for j in range(0,len(R),100000)]); v=torch.cat([Near(R[j:j+100000],l[j:j+100000]).ker(M,*f[1:]) for j in range(0,len(R),100000)]).numpy()
    w=v>best[m]; best[m[w]]=v[w]; pt[m[w]]=R.numpy()[w]; ln_[m[w]]=l.numpy()[w]
h=best>-90; U=2.; d=U*e-best; print('leaves',len(e),'with a point',h.sum(),'| 2e: largest %.3f'%(U*e.max()),'| loss 2e - value: quantiles',np.quantile(d[h],[0,.1,.5,.9,1]).round(3))
for j in np.argsort(-e)[:300:25]: print('leaf %.3f value %.3f'%(U*e[j],best[j]),pt[j].round(5),(b[j,1::2]-b[j,::2]).round(5))
if 'add' in O:
    k=np.flatnonzero(h); n=np.load('/tmp/rl15/all.npz'); q=(ln_[k]+np.clip(d[k],0,4)).astype(np.float32); np.savez('/tmp/rl15/all_new.npz',R=np.concatenate([n['R'],pt[k]]),lin=np.concatenate([n['lin'],q]),hn=int(n['hn'])+len(k)); os.replace('/tmp/rl15/all_new.npz','/tmp/rl15/all.npz'); print(len(k),'added with the loss of their leaf')
    Tc=sorted({tuple(map(int,l.split()[1:])) for l in open(WM) if l[0]=='T'}); g_=np.random.default_rng(1); A_=[]          # thin cells: the 400 worst of 20000 random points, raised to .1 above the threshold
    if Tc:
        b_=np.fromfile(os.path.dirname(os.path.abspath(WM))+'/cert.bin',np.int64) if os.path.exists(os.path.dirname(os.path.abspath(WM))+'/cert.bin') else np.fromfile('/tmp/rl15/dia/cert.bin',np.int64); X_=b_[5+b_[1]:5+b_[1]+b_[3]]/2**28
        for c_ in Tc:
            lo,hi=X_[list(c_)],X_[[k+1 for k in c_]]; x=np.sort(lo+(hi-lo)*g_.random((20000,3)),1)[:,::-1].copy(); x=x[x[:,2]>1e-4]; w=x[:,0]>x[:,1]+x[:,2]; x[w,0]=x[w,1]+x[w,2]*(1-1e-6); x=x[x[:,0]>=x[:,1]]; R=torch.tensor(np.round(x,7)); R=R[ok(R)]
            if len(R)==0: continue
            with torch.no_grad(): l=lin(R); v=Near(R,l).ker(M,*f[1:]); k=v.argsort(descending=True)[:400]
            print('thin',c_,'value %.3f'%v.max()); A_.append((R[k].numpy(),(l[k]+.1-v.max()).numpy()))
    if A_:
        n=np.load('/tmp/rl15/all.npz'); m=sum(len(a[0]) for a in A_); np.savez('/tmp/rl15/all_new.npz',R=np.concatenate([n['R']]+[a[0] for a in A_]),lin=np.concatenate([n['lin']]+[a[1] for a in A_]).astype(np.float32),hn=int(n['hn'])+m); os.replace('/tmp/rl15/all_new.npz','/tmp/rl15/all.npz'); print(m,'thin points added')
