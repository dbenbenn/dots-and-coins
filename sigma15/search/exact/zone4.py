"""zone4.py : whole triangles (r, r, c) with r next to 2: budget -.3 - Phi minus all three losses (zone3.py curves), least value over c"""
import sys,os; sys.path[:0]=['box','.','exact']; import numpy as np,torch
q={}; sys.argv=['x','wZ.pt','cert/wB2.pt','0','x']; os.environ['NODES']='latt'; os.environ['TH']='6'; exec(open('box/train2.py').read().split("if __name__=='__main__'")[0],q)
LL=q['L'].detach()*q['mask'][:,:,None]; M=LL@LL.transpose(1,2); g=np.geomspace(.0011,.5,600); at=lambda T,t:np.interp(t/(2*np.pi)*len(T),np.arange(len(T)),T)
cs=[.002,.004,.008,.012,.016,.03,.06,.12,.25,.5]; Z=[np.load('exact/zone/c%s.npz'%str(c)[1:] if os.path.exists('exact/zone/c%s.npz'%str(c)[1:]) else 'exact/zone/c%s.npz'%c)['T'] for c in cs]
for n in 'ABCD':
    z=np.load('exact/zone/%s.npz'%n); r=float(z['r']); th=2*np.arcsin(g/2/r); base=np.arccos(g/2/r); side=np.array([np.interp(np.log(x),np.log(cs),[at(T,b) for T in Z]) for x,b in zip(g,base)])
    with torch.no_grad(): b=-.3-(q['ker'](R:=torch.tensor(np.stack([g*0+r,g*0+r,g],1)).double(),M)+q['lin'](R)).numpy()
    l=at(z['T'],th); m=b-l-2*side; i=m.argmin(); print('%s r %g setting %s: least margin %.2f at c %.4f (budget %.2f, loss %.2f + 2 x %.2f)'%(n,r,tuple(z['set']),m[i],g[i],b[i],l[i],side[i]),' '.join('%.3f:%.2f'%(g[k],m[k]) for k in range(0,600,75)))
