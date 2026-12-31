"""hard.py T.pt TAG [REF.pt] : the worst triangles of a training run (TAG.hard.npz, certificate TAG.pt): Phi, sides, loss T - REF at the three corners; one line per neighborhood"""
import sys,os; ar=sys.argv[:]; import numpy as np,torch
src=open('box/tab/why.py').read().split("P0=")[0]; sys.argv=["x",ar[1]]+ar[3:4]; exec(src.replace("A,B=","A_,B_=")) ; q={}; sys.argv=["x",ar[1],ar[2]+'.pt','0','x']; os.environ['NODES']='old'; os.environ['TH']='4'; exec(open('box/train2.py').read().split("if __name__=='__main__'")[0],q)
C=np.load(ar[2]+'.hard.npz')['C']; R=torch.tensor(C); 
with torch.no_grad(): v=torch.cat([q['ker'](x)+q['lin'](x) for x in R.split(4000)]).numpy()
i=v.argsort()[::-1]; C,v=C[i],v[i]; C=np.sort(C,1)[:,::-1]; seen=[]; print('hard triangles %d: Phi max %.2f, > 0: %d, > -1: %d'%(len(v),v[0],(v>0).sum(),(v>-1).sum()))
def Tq(r,s,t):          # T with the split cells
    NT,BS,TT=q['NT'],q['BS'],q['TT']; f=lambda x:(lambda i:(i,torch.tensor([(x-float(NT[i]))/float(NT[i+1]-NT[i])]).float()))(int(np.clip(np.searchsorted(q['NS'],x,'right')-1,0,BS-2))); (i,a),(j,b)=f(max(r,float(NT[0]))),f(max(s,float(NT[0]))); h=t/np.pi*1024; k=min(int(h),1023); w=h-k; I=lambda v:torch.tensor([v])
    v=sum(c*((1-w)*TT[i+u,j+z,k]+w*TT[i+u,j+z,k+1]) for u,z,c in ((0,0,(1-a)*(1-b)),(1,0,a*(1-b)),(0,1,(1-a)*b),(1,1,a*b))); return float(v+q['rz'](I(i),I(j),a,b,I(k)))
def corner(x):
    o=[]
    for k in range(3): r,s=x[(k+1)%3],x[(k+2)%3]; r,s=max(r,s),min(r,s); t=np.arccos(np.clip((r*r+s*s-x[k]**2)/(2*r*s),-1,1)); z=[np.array([y]) for y in (r,s,t)]; v=Tq(r,s,t); o.append((r,s,t,v,v-float(B_(*z)[0])))
    return o
for x,p in zip(C,v):
    if any(np.abs(np.log(x/y)).max()<.12 for y in seen): continue
    seen.append(x); print('%6.2f  %8.4f %8.4f %8.4f |'%(p,*x),'  '.join('%.3f/%.3f/%.3f T %.1f loss %.1f'%c for c in corner(x)))
    if len(seen)>=int(os.environ.get('LN','22')): break
