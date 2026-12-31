"""sound.py SEED SECS : bound of pair.py (8-bit strings, all error terms) against converged values of -v at random distances inside the cells and random angles"""
import sys,os,time; sys.path[:0]=['exact','box','.']; from pair import *; from fastv import gram; seed,SECS=int(sys.argv[1]),float(sys.argv[2]); t0=time.time(); rng=np.random.default_rng(seed); LIB.settol(d(1e-3)); n=0; nf=0; lo=[]; worst=(9,)
H=[(2.004,2.004),(2.004,3.4681),(3.4681,3.4681),(4.004,2.004),(5.2955,3.4681),(14.01,14.01),(1.4681,2.004),(1.9999,3.46)]
while time.time()-t0<SECS:
    r,s=H[rng.integers(len(H))] if n%3==0 else np.exp(rng.uniform(np.log(.03),np.log(30),2)) if n%3==1 else rng.uniform(.3,40,2) if n%6==2 else rng.uniform(.3,9,2); f=rng.choice([.5,1,2,4]); na=int(rng.choice([256,512,1024])); nu=int(rng.choice([4,8,16])); cr,cs=cell(r,f*h0(r)),cell(s,f*h0(s)); ns=int(rng.choice([1,1,3])) if max(r,s)<2 else 1; far=bool(max(r,s)>4 and rng.random()<.8); nf+=far; M,L=bound(cr,cs,nu,na,8,far=far,ns=ns,K=(1,1),P=8,DM=6); T=sum(L.values()).numpy(); M=M.numpy()
    p=np.r_[0,1,rng.random(4)]; t=np.r_[0,1,rng.random(4)]; R=np.r_[cr[0]+(cr[1]-cr[0])*p,cs[0]+(cs[1]-cs[0])*t]; NK=2048; C=gram(R,NK,64,8192,3,3).numpy(); th=np.r_[rng.uniform(0,np.pi,300),abs(rng.normal(0,.03,50)),np.pi/3*rng.integers(1,4,50)-abs(rng.normal(0,.01,50))]; th=np.clip(th,0,np.pi); CS=np.cos(np.outer(th,np.arange(NK))); x=th/(2*np.pi)*na; i=np.floor(x).astype(int); g=x-i; at=lambda v:(1-g)*v[i%na]+g*v[(i+1)%na]
    for a in range(6):
        for b in range(6):
            u=sum((p[a] if P else 1-p[a])*(t[b] if Q else 1-t[b])*at(M[P,Q]) for P in (0,1) for Q in (0,1)); e=u+at(T)-CS@C[:,a,6+b]; lo.append(e.min())
            if e.min()<worst[0]: worst=(float(e.min()),float((at(T))[e.argmin()]),round(r,4),round(s,4),float(f),na,nu,round(float(th[e.argmin()]),4))
    n+=1
print('(%d in far mode)'%nf,'%d pairs of cells, %d comparisons, below the true value: %d (by more than .02: %d); worst (difference, loss there, r, s, f, na, nu, angle) %s; median of least %.2f'%(n,len(lo)*400,sum(x<0 for x in lo),sum(x<-.02 for x in lo),worst,np.median(lo)))
