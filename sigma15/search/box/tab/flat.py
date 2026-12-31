"""flat.py T CERT : largest Phi on flat triangles by the smallest side (samples of train2.py, one pass and climbing)"""
import sys,os; import numpy as np,torch; Tf,tag=sys.argv[1:3]; q={}; sys.argv=['x',Tf,tag+'.pt','0','x']; os.environ['NODES']='old'; os.environ.setdefault('SLOSS','.5'); exec(open('box/train2.py').read().split("if __name__=='__main__'")[0],q); torch.set_num_threads(int(os.environ.get('TH','6')))
with torch.no_grad():
    Q=q['L']*q['mask'][:,:,None]; M=Q@Q.transpose(1,2); C=torch.cat([q['sample'](200000) for _ in range(8)]); v=torch.cat([q['ker'](x,M)+q['lin'](x) for x in C.split(20000)]); s=C.sort(1).values; f=s[:,2]>s[:,0]+s[:,1]-1e-3; print(f.sum().item(),'flat of',len(C))
    for a,b in ((0,.05),(.05,1.9),(1.9,4.2),(4.2,10),(10,15),(15,28)): m=f&(s[:,0]>=a)&(s[:,0]<b); w=v[m]; print('smallest side %g-%g: %d, largest %.2f, above -.1: %d'%(a,b,m.sum(),w.max(),(w>-.1).sum()))
