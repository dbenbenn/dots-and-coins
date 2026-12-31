"""ev.py T.pt A.pt B.pt [HARD GLOB] : Phi of two certificates and their mixtures (linear in M) on all hard triangles of a directory and on tiny triangles; largest value (without margins) by region of the smallest side"""
import sys,os,glob,numpy as np,torch; A=sys.argv; torch.set_num_threads(8); os.environ['NODES']='old'; os.environ.setdefault('SLOSS','.5'); os.environ['FARX']='0'
F=glob.glob(A[4] if len(A)>4 else os.path.dirname(A[1])+'/*.hard.npz'); R=np.concatenate([np.load(f)['C'] for f in F]); R=np.unique(np.round(np.sort(R,1),6),axis=0); g=np.random.default_rng(1)
if len(R)>1500000: R=R[g.choice(len(R),1500000,False)]
a=.001*g.random((20000,2))*np.array([1,1]); th=np.pi*g.random(20000); t=np.sqrt(np.maximum(a[:,0]**2+a[:,1]**2-2*a[:,0]*a[:,1]*np.cos(th),0)); w=t<=.001; Z=np.c_[a,t][w]; R=np.concatenate([Z,R]); print(len(F),'files,',len(R),'triangles',len(Z),'tiny'); R=torch.tensor(R); P=[]
for c in A[2:4]:
    sys.argv=['x',A[1],c,'0','x']; q={}; exec(open('box/train2.py').read().split("if __name__=='__main__'")[0],q); o=[]
    with torch.no_grad():
        for k in range(0,len(R),50000): r=R[k:k+50000]; o.append((q['ker'](r)+q['lin'](r)).numpy())
    P.append(np.concatenate(o))
m=R.min(1)[0].numpy(); M=R.max(1)[0].numpy(); reg=dict(tiny=(M<=.001),lt004=(m<.004)&(M>.001),lt05=(m>=.004)&(m<.05),lt1=(m>=.05)&(m<1),lt3=(m>=1)&(m<3),near=(m>=3)&(M<20),far=(m>=3)&(M>=20)); np.savez('/tmp/sigma15-native/ev.npz',R=R.numpy(),a=P[0],b=P[1])
print('t      '+' '.join('%7s'%k for k in reg))
for t in (0,.1,.2,.3,.5,.7,1): p=(1-t)*P[0]+t*P[1]; print('%.2f   '%t+' '.join('%7.3f'%p[w].max() if w.any() else '      .' for w in reg.values()),' above 0:',int((p>0).sum()))
