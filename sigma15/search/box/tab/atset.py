"""atset.py T CERT FILE.npz : Phi at a set of triangles: largest, quantiles, and the largest by region"""
import sys,os; ar=sys.argv[:]; import numpy as np,torch; q={}; sys.argv=['x',ar[1],ar[2]+'.pt','0','x']; os.environ['NODES']='old'; os.environ.setdefault('SLOSS','.5'); exec(open('box/train2.py').read().split("if __name__=='__main__'")[0],q); torch.set_num_threads(4)
with torch.no_grad():
    Q=q['L']*q['mask'][:,:,None]; M=Q@Q.transpose(1,2); C=torch.tensor(np.load(ar[3])['C']).clamp(min=1e-6); C=C[q['ok'](C)]; v=torch.cat([q['ker'](x,M)+q['lin'](x) for x in C.split(4000)]).numpy()
print(len(v),'triangles: quantiles 50 90 99 100 %:',np.percentile(v,[50,90,99,100]).round(3)); C=np.sort(C.numpy(),1); o=np.argsort(-v); seen=set()
for i in o:
    k=tuple(C[i].round(0)); 
    if k in seen: continue
    seen.add(k); print(C[i].round(5),'%.3f'%v[i])
    if len(seen)>=25: break
