"""split.py DIR CERT ABOVE : triangles of the hard set with Phi > ABOVE: the raises at the three corners, Phi without raises, and by class and level of the corners the mean raise"""
import sys,os,collections; import numpy as np,torch; D,tag,AB=sys.argv[1],sys.argv[2],float(sys.argv[3]); q={}; sys.argv=['x',D+'/T.pt',tag+'.pt','0','x']; os.environ['NODES']='old'; os.environ.setdefault('SLOSS','.5'); exec(open('box/train2.py').read().split("if __name__=='__main__'")[0],q); torch.set_num_threads(int(os.environ.get('TH','4'))); sys.path[:0]=['box/tab']; from grid import *
R=torch.tensor(np.load(tag+'.hard.npz')['C']); NS=q['NS']; K=len(NS)-1; L=np.load(D+'/lev.npy')
with torch.no_grad(): v=torch.cat([q['ker'](x)+q['lin'](x) for x in R.split(4000)]).numpy()
m=v>AB; C=R.numpy()[m]; v=v[m]; z=[]; cl=[]; f=lambda x:np.clip(np.searchsorted(NS,x,'right')-1,0,K-1)
for a in range(3):
    x,y,w=C[:,(a+1)%3],C[:,(a+2)%3],C[:,a]; t=np.arccos(np.clip((x*x+y*y-w*w)/(2*x*y),-1,1)); k=np.minimum((t/np.pi*1024).astype(int),1023); i,j=f(x),f(y); p=lambda u,c:torch.tensor(((u-NS[c])/(NS[c+1]-NS[c])).clip(0,1)).float(); T=torch.tensor; z.append(q['rz'](T(i),T(j),p(x,i),p(y,j),T(k)).numpy()); cl.append([(cls(NS[max(a,b)],NS[min(a,b)]),int(L[a,b])) for a,b in zip(i,j)])
z=np.array(z).T; s=z.sum(1); print('%d triangles above %g; sum of raises: 10%% %.2f median %.2f 90%% %.2f; Phi without raises: median %.2f, largest %.2f; kernels+rest'%(len(v),AB,*np.percentile(s,[10,50,90]),np.median(v-s),(v-s).max()))
G=collections.defaultdict(list)
for a in range(3):
    for c,r in zip(cl[a],z[:,a]): G[c].append(r)
for c,r in sorted(G.items()): print('%s level %d: %6d corners, mean raise %.2f, 90%% %.2f'%(*c,len(r),np.mean(r),np.percentile(r,90)))
