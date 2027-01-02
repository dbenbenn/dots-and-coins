"""pool.py : hardest near triangles of box/tab/g41 for cert-o31 with everything but the kernels (lin) -> /tmp/rl15/near.npz; same for the one-far triangles with all of T(y,z)"""
import sys,os,glob; os.environ.update(NODES='old',SLOSS='.5',TH='8'); sys.argv=['x','box/tab/g41/T.pt','box/tab/cert-o31.pt','0','x']; exec(open('box/train2.py').read().split("if __name__=='__main__'")[0]); t0=time.time()
R=np.concatenate([np.load(f)['C'] for f in glob.glob('box/tab/g41/*.hard.npz')]); print(len(R)); R=np.unique(np.round(np.sort(R,1),7),axis=0); R=torch.tensor(R); R=R[ok(R)]; print('unique',len(R),time.time()-t0)
g_=torch.randperm(len(R))[:3000000]; R=R[g_]; V=[]; U_=[]
with torch.no_grad():
    for k in range(0,len(R),100000): r=R[k:k+100000]; l=lin(r); U_.append(l); V.append(ker(r)+l)
v=torch.cat(V); u=torch.cat(U_); tiny=R.max(1).values<.0021; print('max',v.max(),v[~tiny].max(),'above -.3,-.5,-1:',[(v>c).sum().item() for c in (-.3,-.5,-1)],time.time()-t0)
j=torch.where(~tiny,v,v-1).argsort(descending=True)[:400000]; print('lowest kept',v[j[-1]]); np.savez('/tmp/rl15/near.npz',R=R[j].numpy(),lin=u[j].numpy(),v=v[j].numpy())
