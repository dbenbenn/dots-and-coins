"""sim.py DIR T.pt START.pt SECS ROUNDS "loss for r >= 4,loss for r < 4,cost;..." : what would a certificate cost? Trains against the reference T (no loss) + a loss per pair of T cells that depends only on its level, raises the levels at the corners of all triangles above TARGET, repeats.
cost = seconds of kernel time for products per pair of cells of size h0 (f = 1) at that level. Needs only torch. Prints the hours at each round."""
import sys,os,subprocess; import numpy as np,torch; D,Tf,st,secs,RN=sys.argv[1],sys.argv[2],sys.argv[3],sys.argv[4],int(sys.argv[5]); LV=np.array([[float(x) for x in z.split(',')] for z in sys.argv[6].split(';')]); TARGET=float(os.environ.get('TARGET','-.3')); os.makedirs(D,exist_ok=True)
d=torch.load(Tf,weights_only=False); NS=np.array(d['NS']); K=len(NS)-1; ZB=d['Z'].shape[2]; h0=lambda r:max(2e-4,.0216*r) if r<.3 else min(.0054*r,.016); n=np.array([max(1,(b-a)/h0(a)) for a,b in zip(NS[:-1],NS[1:])]); n2=np.outer(n,n)/2          # unordered pairs
ex=[(i,j) for i in range(K) for j in range(K) if 0]; lev=np.zeros((K+1,K+1),int); cost=lambda:(n2*LV[lev[:K,:K],2]).sum()/3600
if not os.path.exists(D+'/T.pt.side.npz'): os.path.exists(Tf+'.side.npz') and subprocess.run(['cp',Tf+'.side.npz',D+'/T.pt.side.npz'])
for rn in range(RN):
    e=dict(d); fr=np.maximum.outer(NS,NS)>=4; e['Z']=torch.tensor(np.where(fr,LV[lev,0],LV[lev,1])).float()[:,:,None].expand(-1,-1,ZB).clone(); torch.save(e,D+'/T.pt')
    env=dict(os.environ,NODES='old' if rn else os.environ.get('NODES','old'),T0='.15' if rn else '.3',T1='.03'); H=D+'/r%d.hard.npz'%(rn-1) if rn else os.environ['HARD']; env['HARD']=H
    z=subprocess.run([sys.executable,'-u','box/train2.py',D+'/T.pt',st,secs,D+'/r%d'%rn],capture_output=True,text=True,env=env); assert z.returncode==0,z.stderr; st=D+'/r%d.pt'%rn; print(z.stdout.splitlines()[-2][:130])
    q={}; sys.argv=['x',D+'/T.pt',st,'0','x']; os.environ['NODES']='old'; exec(open('box/train2.py').read().split("if __name__=='__main__'")[0],q); R=[torch.tensor(np.load(D+'/r%d.hard.npz'%rn)['C'])]
    with torch.no_grad():
        Q=q['L']*q['mask'][:,:,None]; M=Q@Q.transpose(1,2)
        for _ in range(60): A=q['sample'](60000); a=q['ker'](A,M)+q['lin'](A); R.append(A[a>TARGET-.3]); R.append(q['climb'](A[a.argsort(descending=True)[:2000]],4,M)[0])
        R=torch.cat(R); v=torch.cat([q['ker'](x,M)+q['lin'](x) for x in R.split(4000)]).numpy()
    C=R.numpy(); m=v>TARGET; S=set(); f=lambda x:np.clip(np.searchsorted(NS,x,'right')-1,0,K-1)
    for a in range(3): S|=set(map(tuple,np.sort(np.stack([f(C[m][:,(a+1)%3]),f(C[m][:,(a+2)%3])],1),1)))
    cnt=[int((lev[:K,:K]==l).sum()) for l in range(len(LV))]; ch=[(n2*(lev[:K,:K]==l)*LV[l,2]).sum()/3600 for l in range(len(LV))]
    print('round %d: products %.0f h (per level %s), pairs per level %s; max Phi %.2f, %d of %d triangles above %g, %d pairs to raise'%(rn,cost(),' '.join('%.0f'%x for x in ch),cnt,v.max(),m.sum(),len(v),TARGET,len(S)),flush=True)
    if not S: break
    for i,j in S: lev[i,j]=lev[j,i]=min(lev[i,j]+1,len(LV)-1)
    np.save(D+'/lev.npy',lev)
