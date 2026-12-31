"""families.py T.pt : value per triangle (no kernels) on families of 15-point sets, T against T40; negative needed"""
import sys,itertools; a=sys.argv; import numpy as np,torch; rng=np.random.default_rng(0); S3=3**.5
P0=np.concatenate([np.load(f)['X'] for f in ('q15.npz','run_u15.npz','run_w15_3.npz')]); I=np.array(list(itertools.combinations(range(15),3)))
lat=np.array([(2*i+j,S3*j) for i in range(-30,31) for j in range(-30,31)],float); lat=lat[np.hypot(*lat.T)<28]; fam={}
D=np.linalg.norm(P0[:,:,None]-P0[:,None],axis=-1); mx=D.max((1,2)); mn=(D+99*np.eye(15)).min((1,2)); fam['cluster, diameter < .1']=P0[mx<.1]; fam['cluster .1 - .5']=P0[(mx>=.1)&(mx<.5)]; fam['.5 - 2']=P0[(mx>=.5)&(mx<2)]; fam['2 - 4']=P0[(mx>=2)&(mx<4)]; fam['> 4, points apart > 1']=P0[(mx>=4)&(mn>1)]; fam['> 4, close points']=P0[(mx>=4)&(mn<=1)]
fam['lattice chain, spacing 2 (line)']=np.array([[(2.*i,0) for i in range(15)]]); fam['line, spacing 3.99']=np.array([[(3.99*i,0) for i in range(15)]]); fam['line, spacing 3.4641']=np.array([[(2*S3*i,0) for i in range(15)]])
def walk(st,lt): 
    p=[np.zeros(2)]
    for _ in range(14): q=p[rng.integers(len(p))] if rng.random()<.3 else p[-1]; v=st[rng.integers(len(st))] if lt else (lambda r,t:np.array([r*np.cos(t),r*np.sin(t)]))(rng.uniform(1,4),rng.uniform(-.6,.6)); p.append(q+v)
    return np.array(p)
nb=lat[(np.hypot(*lat.T)<4.01)&(np.hypot(*lat.T)>.1)]; east=nb[nb[:,0]>.5]; fam['lattice walks']=np.array([walk(nb,1) for _ in range(300)]); fam['stretched lattice walks']=np.array([walk(east,1) for _ in range(300)]); fam['stretched random walks']=np.array([walk(None,0) for _ in range(300)])
dd=lambda X:np.linalg.norm(X[:,:,None]-X[:,None],axis=-1); src=open('box/train2.py').read().split("if __name__=='__main__'")[0]; V={}
for T in ('T40.pt',a[1]):
    sys.argv=['x',T,'box/t0.pt','0','x']; g={}; exec(src,g); V[T]={}
    for k,X in fam.items():
        if not len(X): continue
        d=dd(X); Tr=np.stack([d[:,I[:,1],I[:,2]],d[:,I[:,0],I[:,2]],d[:,I[:,0],I[:,1]]],-1); ok=d.max((1,2))<=56; Tr=Tr[ok]
        with torch.no_grad(): V[T][k]=torch.cat([g['lin'](r) for r in torch.tensor(Tr.reshape(-1,3)).clamp(min=1e-3).split(200000)]).numpy().reshape(len(Tr),-1).mean(1)
for k in V['T40.pt']: x,y=V['T40.pt'][k],V[a[1]][k]; print('%-34s sets %5d: worst without losses %.2f, with losses %.2f, loss there %.2f'%(k,len(x),x.max(),y.max(),(y-x)[y.argmax()]))
