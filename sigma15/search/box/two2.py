"""two2.py: loss at (r, r), r near 2, over all angles: where is the maximum, which part (w tiles, dl/rs distance step, va between angles)"""
import sys,os; sys.path[:0]=['box','.']; import numpy as np,torch; from fastv import gram; torch.set_num_threads(3)
s=open('box/win.py').read(); A=s.index('import sys,os,time'); B=s.index('g=[];cl=[]'); sys.argv=['x','x']; G={}; exec(s[A:B],G); F=s[s.index('K1=[np.array'):s.index('SUB=1')]+open('box/feats4.py').read(); torch.set_num_threads(3); G['SUB']=1
V={'all':F,'w':F.replace("w=(a*(1-a)).clamp(min=0).sqrt()","w=0*a").replace("w3=m*","w3=0*m*"),'dl':F.replace("dl=up(dl)[k]","dl=0*up(dl)[k]"),'rs':F.replace("rs=up(rs)[k]","rs=0*up(rs)[k]"),'va':F.replace("va=(a*(1-a))","va=0*(a*(1-a))")}
th=np.linspace(0,np.pi,2049); 
for r,lo,hi in ((1.9999,1.9997,2-1e-8),(1.9999,1.99985,1.99995),(2.0001,2+1e-8,2.0003)):
  for na,nu in ((4096,32),(16384,64)):
    k=np.arange(na//2+1); cs=lambda P:np.array([np.cos(t*k[:len(P)])@P for t in th]); X=gram(np.array([r]),na//2,nu,na,4,4)[:,0,0].numpy(); ex=cs(X); R={}
    for nm,src in V.items():
        exec(src,G); G['BETW']=1; G['g']=np.array([lo,r,hi]); G['nf']=3; P=torch.zeros(na//2+1)
        for b in range(nu): x,S=G['feats'](np.array([1]),np.pi/6*b/nu,np.pi/6*(b+1)/nu,na,1,1/nu); P+=(x[:,0]*S*x[:,0]).sum(1)
        P[1:-1]*=2; R[nm]=cs(P.numpy())-ex
    a=R['all']; i=np.argsort(-a)[:200]; i=[z for n,z in enumerate(i) if all(abs(z-y)>40 for y in i[:n])][:5]; print('r %.4f cell [%.5f, %.5f] cells %d bins %d'%(r,lo,hi,na,nu)); [print('   angle %.3f deg (third %.4f): loss %.2f; parts w %.2f dl %.2f rs %.2f between %.2f; -v %.2f'%(np.degrees(th[z]),2*r*np.sin(th[z]/2),a[z],*[a[z]-R[p][z] for p in ('w','dl','rs','va')],ex[z])) for z in i]; print('   median over angles %.3f'%np.median(a),flush=True)
