"""where.py T.pt CERT : largest Phi by region: smallest side x largest side of the triangle (hard set of the certificate + local maxima from random starts)"""
import sys,os; import numpy as np,torch; Tf,tag=sys.argv[1:3]; q={}; sys.argv=['x',Tf,tag+'.pt','0','x']; os.environ['NODES']='old'; os.environ.setdefault('SLOSS','.5'); exec(open('box/train2.py').read().split("if __name__=='__main__'")[0],q); torch.set_num_threads(int(os.environ.get('TH','8'))); R=[torch.tensor(np.load(tag+'.hard.npz')['C'])]
with torch.no_grad():
    Q=q['L']*q['mask'][:,:,None]; M=Q@Q.transpose(1,2)
    for _ in range(int(os.environ.get('STARTS','25'))): A=q['sample'](60000); a=q['ker'](A,M)+q['lin'](A); m=A.min(1).values; [R.append(q['climb'](A[s][a[s].argsort(descending=True)[:1500]],6,M)[0]) for s in (m<.02,(m>=.02)&(m<.3),(m>=.3)&(m<1.5),m>=1.5)]
    R=torch.cat(R); v=torch.cat([q['ker'](x,M)+q['lin'](x) for x in R.split(4000)]).numpy()
C=np.sort(R.numpy(),1); e=[0,.004,.012,.05,.3,1,1.9,2.1,3,4,6,10,60]; a,b=np.searchsorted(e,C[:,0],'right')-1,np.searchsorted(e,C[:,2],'right')-1; print('largest Phi; rows smallest side from, columns largest side from'); print('      ',*['%6g'%x for x in e[:-1]])
for i in range(len(e)-1):
    if (a==i).any(): print('%6g'%e[i],*['%6.2f'%v[(a==i)&(b==j)].max() if ((a==i)&(b==j)).any() else '     .' for j in range(len(e)-1)])
