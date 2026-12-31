"""dloss.py r,s : where the loss of the products with D in the Lean checker's rule (exact/int/loss2.py) comes from: the same loss with errors of D removed one at a time"""
import sys,os; ar=sys.argv[:]; sys.path[:0]=['exact/int']; sys.argv=['x']; import numpy as np, loss2 as Q, files as F; from concurrent.futures import ProcessPoolExecutor
if __name__=='__main__':
    PO=ProcessPoolExecutor(4); Kn,_=F.rule(); r,s=map(float,ar[1].split(',')); n,nu,ns,f,uh,sr=512,16,1,.25,1,3; R=Q.bins2(nu,ns,sr,uh); X,Y=[Q.strings(PO,Q.cell(x,f),n,R,ns,3)[0] for x in (r,s)]
    def mod(S,g): return {k:(g(*v) if len(k)==3 else v) for k,v in S.items()}
    V={'as is':lambda a,b,c,d:(a,b,c,d),'rs of D 0':lambda a,b,c,d:(a,b,c,d*0),'dl of D 0':lambda a,b,c,d:(a,b,c*0,d),'dl and rs 0':lambda a,b,c,d:(a,b,c*0,d*0),'dl, rs 0 where D < 2/4096 around':lambda a,b,c,d:(lambda z:(a,b,c*z,d*z))((np.maximum(np.maximum(a,b),np.maximum(np.roll(a,-1),np.roll(b,1)))>2/4096)),'dl, rs 0, D < 2/4096 removed':lambda a,b,c,d:(a*(a>2/4096),b*(b>2/4096),c*0,d*0)}
    for k,g in V.items(): t=Q.loss(mod(X,g),mod(Y,g),R,ns,Kn); print('%-40s'%k,{q:round(v,2) for q,v in t.items() if q[0]=='D'},'sum %.2f'%sum(v for q,v in t.items() if q[0]=='D'),flush=True)
    for S,x in ((X,r),(Y,s)): v=[v for k,v in S.items() if len(k)==3]; print(x,'mean over strings: D %.4f, dl %.4f, rs %.4f, share of tiles with D > 2/4096 %.3f'%tuple(np.mean([z(v_) for v_ in v]) for z in (lambda u:u[0].mean(),lambda u:u[2].mean(),lambda u:u[3].mean(),lambda u:(u[0]>2/4096).mean())))
