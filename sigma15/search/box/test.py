"""bound(box) >= Phi at points inside, and how tight, on random boxes"""
import numpy as np,subprocess
z=np.load('box/s5.bin.test.npz'); C=-np.sort(-z['C'],1); v=z['v']; rng=np.random.default_rng(0); C=np.tile(C,(12,1)); v=np.tile(v,12)
h=10**rng.uniform(-7,-1,(len(C),1))*C*rng.random((len(C),3)); a=np.maximum(C-h*rng.random(h.shape),.001); b=np.minimum(a+h,56); b=np.maximum(b,C)
o=subprocess.run(['./box/bb15','box/s5.bin','0','1','8','8','t'],input='\n'.join(' '.join('%.12f %.12f'%(x,y) for x,y in zip(p,q)) for p,q in zip(a,b)),capture_output=True,text=True).stdout.split(); o=np.array(o,float); d=o-v; w=(h/C).max(1); ok=o<1e8
print('boxes',ok.sum(),'violations beyond 1e-3:',(d[ok]<-1e-3).sum(),'min',d[ok].min())
for lo in range(-7,-1): m=ok&(w>10.**lo)&(w<=10.**(lo+1)); print('relative width 1e%d..: median excess %.4f, 90%% %.4f'%(lo,np.median(d[m]),np.quantile(d[m],.9)))
