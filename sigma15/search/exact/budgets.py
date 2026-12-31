"""budgets.py CERT.pt OUT.npz SEED PER_REGION [HARD.npz] : random pairs (r, s) per region with the value of -v and Phi (without losses) on 1024 angles. fitx.py reads this."""
import sys,os,time; sys.path[:0]=['box','.']; import numpy as np,torch; from fastv import gram; t0=time.time(); cert,out,seed,NP=sys.argv[1],sys.argv[2],int(sys.argv[3]),int(sys.argv[4]); hard=sys.argv[5] if len(sys.argv)>5 else None
q={}; sys.argv=['x','wZ.pt',cert,'0','x']; os.environ['NODES']='latt'; exec(open('box/train2.py').read().split("if __name__=='__main__'")[0],q); torch.set_num_threads(int(os.environ.get('TH','8'))); rng=np.random.default_rng(seed); print('loaded %.0fs'%(time.time()-t0))
E=[.002,.05,.3,1.5,4,9,14,28,55.9]; L=q['L'].detach()*q['mask'][:,:,None]; M=L@L.transpose(1,2); P=[]
if hard and ',' in hard: P=[(9,9,*[float(y) for y in x.split(',')]) for x in hard.split(';')]
elif hard:
    H=np.sort(np.load(hard)['C'][:3000],1); LT=[2,3.4641016151,4,5.2915026221,6,6.9282032303,7.2111025509,8,10,12,14,16,20,24,28,3.4641016151*4,3.4641016151*6]
    for x in H[rng.permutation(len(H))[:NP]]: a=rng.permutation(3); P.append((8,8,max(x[a[0]],x[a[1]]),min(x[a[0]],x[a[1]])))
    LP=[(LT[a]+e,LT[b]+f) for a in range(len(LT)) for b in range(a+1) for e,f in ((0,0),(1e-3,-1e-3))]; P+=[(9,9,*LP[z]) for z in rng.permutation(len(LP))[:NP]]
else:
    for i in range(8):
        for j in range(i+1):
            for _ in range(NP): sm=i<=1; f=lambda i:np.exp(rng.uniform(np.log(E[i]),np.log(E[i+1]))) if sm else rng.uniform(E[i],E[i+1]); P.append((i,j,f(i),f(j)))
P=[P[z] for z in rng.permutation(len(P))] if not hard else P; th=np.arange(1,1025)*np.pi/1024; k=np.arange(1024); CS=np.cos(np.outer(th,k)); phi=np.full((len(P),1024),np.nan); ex=np.zeros((len(P),1024))
G=8
for g in range(0,len(P),G):
    R=np.array([x for p in P[g:g+G] for x in p[2:]]); C=gram(R,1024,64,2048,4,3).numpy()
    for m,p in enumerate(P[g:g+G]):
        r,s=p[2:]; ex[g+m]=CS@C[:,2*m,2*m+1]; c=np.sqrt(np.maximum(r*r+s*s-2*r*s*np.cos(th),0)); ok=(c>=.001)&(c<=56)&(c>abs(r-s)); T=torch.tensor(np.stack([np.full(1024,r),np.full(1024,s),c],1)[ok])
        if len(T):
            with torch.no_grad(): phi[g+m,ok]=(q['ker'](T,M)+q['lin'](T)).numpy()
np.savez(out,P=np.array(P),phi=phi.astype(np.float32),ex=ex.astype(np.float32)); print('%d pairs, %.0fs'%(len(P),time.time()-t0))
