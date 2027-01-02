"""pool2.py : ALL near hard triangles of g41 + fresh samples with lin -> /tmp/rl15/all.npz"""
import sys,os,glob; os.environ.update(NODES='old',SLOSS='.5',TH='6'); sys.argv=['x','box/tab/g41/T.pt','box/tab/cert-o31.pt','0','x']; exec(open('box/train2.py').read().split("if __name__=='__main__'")[0]); t0=time.time()
R=np.concatenate([np.load(f)['C'] for f in glob.glob('box/tab/g41/*.hard.npz')]); R=np.unique(np.round(np.sort(R,1),7),axis=0); R=torch.tensor(R); R=torch.cat([R]+[sample(300000) for _ in range(8)]); R=R[ok(R)]; print(len(R),time.time()-t0)
with torch.no_grad(): U_=torch.cat([lin(R[k:k+100000]) for k in range(0,len(R),100000)])
np.savez('/tmp/rl15/all.npz',R=R.numpy(),lin=U_.numpy()); print(time.time()-t0)
