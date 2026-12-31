"""predict.py HARD.npz rows... : on the binding triangles of a run: total loss of T72 (tiles + fit) against the tile loss of candidate parameters (all known losses, native angles).
row = near_scale,far_step,na_near,na_far,nu : local step = near_scale * (step of U3) below 9, far_step beyond"""
import sys,os; sys.path[:0]=['box','.']; import numpy as np,torch; from fastv import gram; th=int(os.environ.get('TH','4')); hard=sys.argv[1]; rows=[tuple(float(x) for x in a.split(',')) for a in sys.argv[2:]]; s=open('box/win.py').read(); A=s.index('import sys,os,time'); B=s.index('g=[];cl=[]'); sys.argv=['x','x']; G={}; exec(s[A:B],G); K=s[s.index('K1=[np.array'):s.index('SUB=1')]; exec(K+open('box/feats4.py').read(),G); torch.set_num_threads(th); G['SUB']=int(os.environ.get('SUB','1')); step0=G['step']
X=np.sort(np.load(hard)['C'][:5000],1); keep=[]
for x in X:
    if x[2]<=x[0]+x[1]-1e-9 and x[0]>.0011 and all(np.abs(np.log(x/y)).max()>.12 for y in keep): keep.append(x)
    if len(keep)==24: break
X=np.array(keep); R=np.unique(X); ix={z:i for i,z in enumerate(R)}
def ang(y): return [(ix[y[(c+1)%3]],ix[y[(c+2)%3]],np.arccos(np.clip((y[(c+1)%3]**2+y[(c+2)%3]**2-y[c]**2)/(2*y[(c+1)%3]*y[(c+2)%3]),-1,1))) for c in range(3)]
def corners(P): k=np.arange(len(P)); return np.array([sum((P[:,p,q]*np.cos(k*t)).sum() for p,q,t in ang(y)) for y in X])
ex=corners(gram(R,1024,64,2048,4,3).numpy()); q={}; sys.argv=['x','T72.pt','box/t0.pt','0','x']; exec(open('box/train2.py').read().split("if __name__=='__main__'")[0],q); torch.set_num_threads(th); sd=np.array([q['C1']+sum(np.interp(z,q['G1'].numpy(),q['S1'].numpy()) for z in y) for y in X]); out=[q['lin'](torch.tensor(X)).numpy()-sd-ex]
for ns_,fs,n1,n2,nu in rows:
    nu=int(nu); V=torch.zeros(1,len(R),len(R)); res=np.zeros((len(R),)*2); P=None; gg=np.concatenate([[r-h,r,r+h] for r in R for h in [ns_*step0(r) if r<9 else fs]]); gg=np.maximum(gg,1e-5); G['g']=gg; G['nf']=len(gg); na=int(max(n1,n2)); Ps={}
    for m in sorted({int(n1),int(n2)}):
        ns=1; P=torch.zeros(m//2+1,len(R),len(R)); fc=torch.full((m//2+1,),2.); fc[0]=fc[-1]=1
        for b in range(nu):
            f=[]
            for i in range(len(R)): x,S=G['feats'](np.array([3*i+1]),np.pi/6*b/nu,np.pi/6*(b+1)/nu,m,ns,1/nu); f.append(x)
            f=torch.cat(f,1); torch.baddbmm(P,f*S,f.transpose(1,2),out=P)
        Ps[m]=(P*fc[:,None,None]).numpy()
    near=X.max(1)<9; out.append(np.where(near,corners(Ps[int(n1)]),corners(Ps[int(n2)]))-ex)
out=np.array(out).T; print('columns: T72 total, then',rows)
for y,o in zip(X,out): print('  %7.3f %7.3f %7.3f '%tuple(y),' '.join('%6.2f'%z for z in o))
w=X.max(1)<9; print('ratio of means to T72: near',(out[w].sum(0)/out[w,0].sum()).round(2),' far',(out[~w].sum(0)/max(out[~w,0].sum(),1e-9)).round(2))
