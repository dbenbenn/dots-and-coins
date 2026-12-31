"""claims.py : the claims of the changed pair bound (box/RESUME.md, 6) that the derivation needs one by one, on real strings (box/tab/gram2.py, read only; CACHE must point outside box/).
1  |m| <= up (used for rs * up')            2  rs * up' has to cover rs * |step of ec'| as well         3  dl * |second difference of ec'| is a loss of the angle CELL, interpolated in the angle it is too small near one end
4  sd of E = D + t N: concave between nodes and between quarter shifts, so node values + errors need not be an upper bound. Truth: strings of a cell of width 1e-9 with 16 times as many tiles."""
import os,sys; assert 'box' not in os.environ['CACHE']; sys.path[:0]=['box/tab']; import numpy as np; from gram2 import *
na,nu,ns=512,16,2; out=[]
for x in (.05,.6,1.7,2.002,3.4641,5.2,9.0):
  for f in (1.,.25):
    c=cell(x,f*h0(x)); Z=Strings([c],na,nu,ns,0,P=8,DM=6); m=np.array(Z.m[0]).astype(float)/2**Z.Q; sl=np.concatenate(Z.sl); W=np.concatenate(Z.W); big=W>1e-3*W.max(); m=m[big]; s_=sl[big]; r=lambda k,j:np.roll(m[:,k],-j,1)
    e1=max((abs(m[:,0])-m[:,6]).max(),(abs(m[:,1])-m[:,6]).max()); d1=abs(r(12,1)-m[:,12]); d2=abs(r(12,2)-2*r(12,1)+m[:,12]); e2=(np.maximum(abs(r(0,0)),abs(r(1,0)))+d1-np.maximum(m[:,6],np.roll(m[:,6],-1,1))).max(); rs=m[:,5].mean(1).max(); e3=(d2-np.roll(d2,-1,1)).max(); dl=m[:,2].mean(1).max()
    ex=[-9,-9]; K=16; tq=[.1,.37,.5,.81]
    for t in tq:
        z=c[0]+t*(c[1]-c[0]); T=Strings([(z,z+1e-9)],na*K,nu,ns,0,P=1,DM=6); M=np.array(T.m[0])[big].astype(float)/2**T.Q
        # digits (without centering) of thin cells: m0 with the partial sums' shift is harmless for sums over 16 tiles
        cs=np.concatenate([np.zeros((len(M),1)),np.cumsum(np.concatenate([M[:,0],M[:,0,:K]],1),1)],1); q=(cs[:,K:]-cs[:,:-K])[:,:na*K+1]/K
        for i,(ty,l) in enumerate(s_):
            if ty: continue
            j=[k for k,(a,b) in enumerate(s_) if a==1 and b==l and k>i]
            if not j: continue
            tv=TV[l//ns]; D,N=q[i],q[j[0]]; v=np.sqrt(np.maximum(0,D+tv*tv*N-(D+tv*N)**2)); ex[0]=max(ex[0],(v[:-1:K]-m[i,8]).max()); g=np.max([v[a:na*K:K][:na] for a in range(K)],0); ex[1]=max(ex[1],(g-m[i,11]).max())
    print('r %.4f f %.2f: |m|-up %.4f; |m|+step ec-up %.3f (mean rs %.1e); second difference: %.3f lost at one end (mean dl %.1e); sd of E: tile %+.4f shifted tile %+.4f'%(x,f,e1,e2,rs,e3,dl,*ex),flush=True)
