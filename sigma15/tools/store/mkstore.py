"""mkstore.py T.pt OUTDIR [NB=16] : a state of the tables (T = TT + Z, box/tab/grid.py) -> bytes of Sigma15/StoR.lean (`Raw`): tv.bin, rz.bin, ix.bin, meta.json; sample.npy: random lookups with exact values for check.py.
T = (tv + 2 rz - 2 oT) / 2^16; tv = TT + 8, rz = Z / 2 + 2, oT = 6 (units 1); everything rounded up. Bins: the largest raise of 1024 / (16 NB) angle steps."""
import sys,json,numpy as np,torch,time
src,out=sys.argv[1:3]; NB=int(sys.argv[3]) if len(sys.argv)>3 else 16; B=16*NB; w=1024//B; U=65536; t0=time.time()
d=torch.load(src,weights_only=False,mmap=True); NS=np.asarray(d['NS'],float); K=len(NS); TT,Z,SX,SM,SZ=d['TT'],d['Z'],d['SX'].numpy(),d['SM'].numpy(),d['SZ']
Y=8*np.round(NS*2**25).astype(np.int64); assert (np.diff(Y)>0).all()  # multiples of 8: a cell of T has up to 8 parts, and their ends must be whole (StoQ sideOK)
assert float(TT.min())>-8
with open(out+'/tv.bin','wb') as f:
    for k in range(K):
        v=np.ceil((TT[k,:k+1].numpy().astype(np.float64)+8)*U).astype(np.uint32); assert v.max()<2**24
        f.write(v.view(np.uint8).reshape(-1,4)[:,:3].tobytes())
rg=np.random.default_rng(1); qs=rg.integers(0,1<<30,(4000,6)); ks=[]; el=[]          # sample for check.py, taken in the same pass: the state may be rewritten meanwhile
spl=np.argwhere(np.tril(SM[:K-1,:K-1])>1); ks=[tuple(map(int,spl[x[0]%len(spl)])) if i%2 and len(spl) else (lambda c:(c,int(x[1]%(c+1))))(int(x[0]%(K-1))) for i,x in enumerate(qs)]; todo={}
for i,k in enumerate(ks): todo.setdefault(k,[]).append(i)
ix=[]; n=0; loss=[0.,0.]; mx=0
with open(out+'/rz.bin','wb') as f:
    for c in range(K-1):
        rows=[]
        for e in range(c+1):
            s=max(1,int(SM[c,e])); ix.append(s+256*n)
            if s==1: R=Z[c,e][None].numpy()
            else:
                o=int(SX[c,e]); R=SZ[o:o+s*s].numpy()
                if c==e: R=R[[a*s+b for a in range(s) for b in range(a+1)]]
            for i in todo.get((c,e),[]):
                a,b_=int(qs[i,2]%s),int(qs[i,3]%s)
                if c==e and b_>a: a,b_=b_,a
                x0=int(qs[i,4]%1024); x1=x0+1+int(qs[i,5]%(1024-x0)); z=R[a*(a+1)//2+b_ if c==e else a*s+b_].astype(float); lo=x0//w*w; hi=((x1-1)//w+1)*w
                el.append([c,e,a,b_,x0,x1,s,(float(TT[c,e,x0])+8)*U,(z[lo:lo+w].max()/2+2)*U,(z[lo:hi].max()/2+2)*U])
            rows.append(R); n+=len(R)
        R=np.concatenate(rows).astype(np.float64)/2+2; assert R.min()>0
        b=R.reshape(len(R),B,w).max(2); base=np.floor(b.min(1)*4096).astype(np.int64); fac=np.maximum(1,np.ceil((b.max(1)*U-base*16)/255)).astype(np.int64); v=np.ceil((b*U-base[:,None]*16)/fac[:,None]).astype(np.int64); assert v.min()>=0 and v.max()<=255 and base.max()<U and fac.max()<U
        q=np.zeros((len(R),4+17*NB),np.uint8); q[:,0]=base&255; q[:,1]=base>>8; q[:,2]=fac&255; q[:,3]=fac>>8; q[:,4:4+NB]=v.reshape(len(R),NB,16).max(2); q[:,4+NB:]=v; f.write(q.tobytes())
        loss[0]+=2*(b.mean(1)-R.mean(1)).sum(); loss[1]+=2*((base[:,None]*16+fac[:,None]*v)/U-b).mean(1).sum(); mx=max(mx,b.max())
np.array(ix,np.uint32).tofile(out+'/ix.bin'); json.dump(dict(Y=Y.tolist(),oT=6*U,w=w,nb=NB,rows=n,pairs=len(ix),src=src),open(out+'/meta.json','w'))
np.save(out+'/sample.npy',np.array(el))
print('nodes %d, rows %d, mean loss: bins %.4f, bytes %.4f, largest raise %.2f, %.0f s'%(K,n,loss[0]/n,loss[1]/n,mx,time.time()-t0))
