"""pool.py T.pt DIR OUT.hard.npz N CERT.pt .. : one file with the N triangles of all DIR/*.hard.npz that lie highest for one of the certificates (a quarter of N at random from the rest above -1.5): a start of the training is then a matter of seconds, not of minutes"""
import sys,os,glob,numpy as np,torch; A=sys.argv; torch.set_num_threads(8); os.environ['NODES']='old'; os.environ.setdefault('SLOSS','.5'); os.environ['FARX']='0'; N=int(A[4])
F={os.path.realpath(f) for f in glob.glob(A[2]+'/*.hard.npz')}; R=np.concatenate([np.load(f)['C'] for f in F]); n0=len(R); R=np.unique(np.round(np.sort(R,1),7),axis=0); print(len(F),'files',n0,'triangles, different',len(R),flush=True); R=torch.tensor(R); best=torch.full((len(R),),-99.)
for c in A[5:]:
    sys.argv=['x',A[1],c,'0','x']; q={}; exec(open('box/train2.py').read().split("if __name__=='__main__'")[0],q)
    with torch.no_grad(): best=torch.maximum(best,torch.cat([q['ker'](r)+q['lin'](r) for r in R.split(50000)]))
    print(c,'largest %.3f'%best.max(),flush=True)
j=best.argsort(descending=True); a=j[:N*3//4]; b=j[N*3//4:]; b=b[best[b]>-1.5]; b=b[torch.randperm(len(b))[:N//4]]; k=torch.cat([a,b]); np.savez(A[3],C=R[k].numpy()); print('kept',len(k),'lowest of the top %.3f'%best[a[-1]])
