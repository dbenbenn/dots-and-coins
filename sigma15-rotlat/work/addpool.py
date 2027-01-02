"""addpool.py HARD.npz .. : adds near triangles (key C) to the pool /tmp/rl15/all.npz, with their part that does not depend on the certificate; repeated entries of the hard ones: x4 around each"""
import sys,os; F=sys.argv[1:]; os.environ.update(NODES='old',SLOSS='.5',TH='4'); sys.argv=['x','box/tab/g41/T.pt','box/tab/cert-o31.pt','0','x']; exec(open('box/train2.py').read().split("if __name__=='__main__'")[0])
R=np.concatenate([np.load(f)['C'] for f in F]); R=np.unique(np.round(np.sort(R,1),7),axis=0); R=torch.tensor(R); R=R[ok(R)]
with torch.no_grad(): u=torch.cat([lin(R[k:k+100000]) for k in range(0,len(R),100000)])
n=np.load('/tmp/rl15/all.npz'); a,b=np.concatenate([n['R'],R.numpy()]),np.concatenate([n['lin'],u.numpy()]); np.savez('/tmp/rl15/all_new.npz',R=a,lin=b,hn=len(R)+(int(n['hn']) if 'hn' in n else 0)); os.replace('/tmp/rl15/all_new.npz','/tmp/rl15/all.npz'); print(len(R),'added, pool',len(a))
