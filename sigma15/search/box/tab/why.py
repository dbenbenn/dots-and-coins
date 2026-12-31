"""why.py T.pt [REF.pt] : the corners (r, s, angle) that carry the loss T - REF in the worst real sets of every kind (REF: values without losses)"""
import sys,itertools; import numpy as np,torch; torch.set_num_threads(4); S3=3**.5; a=sys.argv
def load(f):
    d=torch.load(f,weights_only=False,mmap=True); NS=d['NS']
    if 'TT' in d: g=lambda i,j,k:d['TT'][i,j,k].numpy()
    else: cs=np.cos(np.arange(1025)[:,None]*np.pi/1024*np.arange(d['Q'].shape[2])); g=lambda i,j,k:(d['Q'][i,j].numpy()*cs[k]).sum(-1)
    ZE=d['ZE'] if 'ZE' in d else np.arange(33)*32
    def v(r,s,t):
        i,j=[np.clip(np.searchsorted(NS,x,'right')-1,0,len(NS)-2) for x in (r,s)]; p,q=[np.clip((x-NS[k])/(NS[k+1]-NS[k]),0,1) for x,k in ((r,i),(s,j))]; h=t/np.pi*1024; k=np.clip(h.astype(int),0,1023); f=h-k
        w=lambda i,j:(1-f)*g(i,j,k)+f*g(i,j,k+1); return (1-p)*(1-q)*w(i,j)+p*(1-q)*w(i+1,j)+(1-p)*q*w(i,j+1)+p*q*w(i+1,j+1)+d['Z'][i,j,np.searchsorted(ZE,k,'right')-1].numpy()
    return v
A,B=load(a[1]),load(a[2] if len(a)>2 else 'T40.pt'); P0=np.concatenate([np.load(f)['X'] for f in ('q15.npz','run_u15.npz','run_w15_3.npz')]); I=np.array(list(itertools.combinations(range(15),3)))
D=np.linalg.norm(P0[:,:,None]-P0[:,None],axis=-1); mx=D.max((1,2)); mn=(D+99*np.eye(15)).min((1,2)); rng=np.random.default_rng(0)
for nm,m in (('< .1',mx<.1),('.1-.5',(mx>=.1)&(mx<.5)),('.5-2',(mx>=.5)&(mx<2)),('2-4',(mx>=2)&(mx<4)),('> 4 apart',(mx>=4)&(mn>1)&(mx<=56)),('> 4 close',(mx>=4)&(mn<=1)&(mx<=56))):
    ix=np.where(m)[0]; ix=ix[rng.permutation(len(ix))[:250]]; o=[]
    for z in ix:
        d=D[z]; r=np.concatenate([d[I[:,x],I[:,y]] for x,y in ((0,1),(0,2),(1,0))]); s=np.concatenate([d[I[:,x],I[:,y]] for x,y in ((0,2),(1,2),(1,2))]); r,s=d[I[:,[0,1,2]],I[:,[1,2,0]]].T.ravel(),d[I[:,[0,1,2]],I[:,[2,0,1]]].T.ravel(); c=d[I[:,[1,2,0]],I[:,[2,0,1]]].T.ravel(); r,s=np.maximum(np.maximum(r,s),1e-3),np.maximum(np.minimum(r,s),1e-3); t=np.arccos(np.clip((r*r+s*s-c*c)/(2*r*s),-1,1)); o.append(np.stack([r,s,t,A(r,s,t)-B(r,s,t)],1))
    o=np.array(o); tot=o[...,3].sum(1)/len(I); w=tot.argmax(); x=o[w]; E=[0,.003,.03,.3,1.9,2.1,4,9,60]; h=np.zeros((8,8)); np.add.at(h,(np.searchsorted(E,x[:,0],'right')-1,np.searchsorted(E,x[:,1],'right')-1),x[:,3]/len(I)); k=x[:,3].argsort()[::-1]
    print('== %s: loss per triangle, worst set %.2f, median %.2f; diameter %.3f. By (longer, shorter) distance:'%(nm,tot.max(),np.median(tot),mx[ix[w]]),' '.join('(%g,%g) %.2f'%(E[i],E[j],h[i,j]) for i,j in sorted(zip(*np.where(h>.05)),key=lambda q:-h[q]))[:400]); print('   largest corners:',' '.join('%.4f/%.4f/%.3f:%.1f'%tuple(x[i]) for i in k[[0,3,10,30,60,100]]),flush=True)
