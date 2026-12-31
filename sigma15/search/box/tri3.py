"""tri3.py CERT.pt : whole triangles near (2, 2, c): budget -MARGIN - Phi without losses against the sum of the three corner losses, by level"""
import sys,os,time; sys.path[:0]=['box','.']; import numpy as np,torch; from fastv import gram; cert,seed,NP=sys.argv[1],0,0; th=int(os.environ.get('TH','3')); MG=float(os.environ.get('MARGIN','.3')); t0=time.time(); SECS=float(os.environ.get('SECS','70')); SM=int(os.environ.get('SMALL','0'))
s=open('box/win.py').read(); A=s.index('import sys,os,time'); B=s.index('g=[];cl=[]'); sys.argv=['x','x']; G={}; exec(s[A:B],G); exec(s[s.index('K1=[np.array'):s.index('SUB=1')]+open('box/feats4.py').read(),G); G['SUB']=1; TRI=[tuple(float(z) for z in x.split(',')) for x in os.environ['TRI'].split(';')]
q={}; sys.argv=['x','wZ.pt',cert,'0','x']; os.environ['NODES']='latt'; exec(open('box/train2.py').read().split("if __name__=='__main__'")[0],q); torch.set_num_threads(th); rng=np.random.default_rng(seed)
E=[.002,.05,.3,1.5,4,9,14,28,55.9]; reg=[(0,0),(1,0),(1,1)] if SM else [(i,j) for i in range(8) for j in range(i+1)]; h0=lambda r:max(2e-4,.0216*r) if r<.3 else min(.0054*r,.016); LV=[(4*2.**-j,min(16384,512*2**j),min(64,int(8*2**(j/2)))) for j in range(8)]
KK=np.array(sorted({abs((i*i+i*j+j*j)**.5*2+e) for i in range(30) for j in range(30) for e in (-2,0,2)}))
def sten(x,h):          # cells never straddle a kink |lattice length + {-2,0,2}| below 10.2
    k=KK[(KK<10.2)&(KK>.01)]; a=k[(k<=x)&(k>x-h)]; b=k[(k>x)&(k<x+h)]; lo=a.max()+1e-7 if len(a) else x-h; hi=b.min()-1e-7 if len(b) else x+h; m=min(max(x,lo+1e-8),hi-1e-8); return [lo,m,hi]

L=q['L'].detach()*q['mask'][:,:,None]; M=L@L.transpose(1,2)
LS=[(int(a),int(b),int(c)) for a,b,c in (x.split(',') for x in os.environ.get('LEVELS','5,1,64;6,1,64;7,1,64;7,1,128').split(';'))]          # level, bands, bins
def corner(r,s_,t,lev,ns,nu):
    f,na=4*2.**-lev,min(16384,512*2**lev); ns=max(ns,8 if max(r,s_)<.3 else 4 if min(r,s_)<.3 else 1); gg=np.concatenate([sten(x,f*h0(x)) for x in (s_,r)]); G['g']=gg; G['nf']=6; P=torch.zeros(na//2+1)
    for b in range(nu): x,S=G['feats'](np.array([1]),np.pi/6*b/nu,np.pi/6*(b+1)/nu,na,ns,1/nu); y,_=G['feats'](np.array([4]),np.pi/6*b/nu,np.pi/6*(b+1)/nu,na,ns,1/nu); P+=(x[:,0]*S*y[:,0]).sum(1)
    P[1:-1]*=2; k=np.arange(len(P)); return (np.cos(k*t)*P.numpy()).sum()
def exact(r,s_,t): return (gram(np.array([s_,r]),2048,64,4096,8,4)[:,0,1].numpy()*np.cos(np.arange(2048)*t)).sum()
for y in TRI:
    C=torch.tensor([y],dtype=torch.float64)
    with torch.no_grad(): phi=float((q['ker'](C,M)+q['lin'](C))[0]); print('(%.4f, %.4f, %.4f): Phi without losses %.2f, budget %.2f;'%(*y,phi,-MG-phi),end=' ')
    A=[(y[(c+1)%3],y[(c+2)%3],np.arccos(np.clip((y[(c+1)%3]**2+y[(c+2)%3]**2-y[c]**2)/(2*y[(c+1)%3]*y[(c+2)%3]),-1,1))) for c in range(3)]; ex=[exact(*a) for a in A]
    for lv,ns,nu in LS: l=[corner(*a,lv,ns,nu)-e for a,e in zip(A,ex)]; print('level %d x%d bins %d: %.2f (%s)'%(lv,ns,nu,sum(l),' '.join('%.2f'%z for z in l)),'fits' if sum(l)<=-MG-phi else 'NO',end='; ',flush=True)
    print()
