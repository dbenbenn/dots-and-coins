"""tilescan.py: tile loss (3 corners) of single far triangles against step h, bins, cells, bands. Args: rows 'h,nu,na,ns' ..."""
import sys,os; sys.path[:0]=['box']; import numpy as np,torch; from fastv import gram; torch.set_num_threads(int(os.environ.get('TH','4')))
rows=[tuple(float(x) for x in a.split(',')) for a in sys.argv[1:]]; s=open('box/win.py').read(); A=s.index('import sys,os,time'); B=s.index('g=[];cl=[]'); C=s.index('K1=[np.array'); D=s.index('CS={}'); sys.argv=['x','x']; G={}; exec(s[A:B]+open('box/feats4.py').read(),G); G['BETW']=int(os.environ.get('BETW','1')); torch.set_num_threads(int(os.environ.get('TH','4')))
TR=np.array([(14.013,14.021,28.03),(17.714,20.75,38.46),(2.003,14.107,16.107),(17.286,19.25,19.26),(2.003,26.01,26.02),(2.003,45.25,47.21),(.22,33.18,33.25),(.31,55.7,55.75),(2.006,17.43,19.25),(10.716,10.716,10.716),(2.,2.,3.4641)])
R=np.unique(TR); ix={z:i for i,z in enumerate(R)}; ang=lambda y,c:(y[(c+1)%3],y[(c+2)%3],np.arccos(np.clip((y[(c+1)%3]**2+y[(c+2)%3]**2-y[c]**2)/(2*y[(c+1)%3]*y[(c+2)%3]),-1,1)))
E=gram(R,2048,64,4096,4,3).numpy(); k=np.arange(2048); ex=[sum((E[:,ix[p],ix[q]]*np.cos(k*t)).sum() for p,q,t in (ang(y,c) for c in range(3))) for y in TR]
print('%-26s'%'triangles',' '.join('%5.1f/%4.1f/%4.1f'%tuple(y) for y in TR))
for h,nu,na,ns in rows:
    nu,na,ns=int(nu),int(na),int(ns); F=0.; hh=lambda r:min(h,.0054*r) if r>=.3 else .0216*r; gg=np.concatenate([[r-hh(r),r,r+hh(r)] for r in R]); G['g']=gg; G['nf']=len(gg); G['SUB']=2; NK=na//2+1; P=torch.zeros(NK,len(R),len(R)); fc=torch.full((NK,),2.); fc[0]=fc[-1]=1
    for b in range(nu):
        f=[]
        for i in range(len(R)): x,S=G['feats'](np.array([3*i+1]),np.pi/6*b/nu,np.pi/6*(b+1)/nu,na,ns,1/nu); f.append(x)
        f=torch.cat(f,1); torch.baddbmm(P,f*S,f.transpose(1,2),out=P)
    P=(P*fc[:,None,None]).numpy(); kk=np.arange(NK); v=[sum((P[:,ix[p],ix[q]]*np.cos(kk*t)).sum() for p,q,t in (ang(y,c) for c in range(3))) for y in TR]
    print('h %.3f bins %2d cells %5d x%d  '%(h,nu,na,ns),' '.join('%15.2f'%(a-b) for a,b in zip(v,ex)),flush=True)
