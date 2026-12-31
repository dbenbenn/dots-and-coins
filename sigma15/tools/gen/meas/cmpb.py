"""cmpb.py prep NAME CLASSES n : samples pairs of C cells per class with the levels of g3, computes the tables' bound; cmpb.py eval NAME TAG : compares with Lean's (Ev.lean)"""
import os,sys,pickle; os.environ['CACHE']='/tmp/sigma15-native/gen/cache'; os.environ['TH']='4'; os.environ['REMOTE']='0'; os.makedirs(os.environ['CACHE'],exist_ok=True); sys.path[:0]=['box/tab']
import numpy as np,torch; from grid import *; G_='/tmp/sigma15-native/gen/'; D='box/tab/g3'
def samples(name,cls_,n,seed=1):
    rg=np.random.default_rng(seed); d=torch.load(D+'/T.pt',weights_only=False,mmap=True); NS=d['NS']; lev=np.maximum(np.load(D+'/lev.npy'),0); g=Grid(NS); K=g.K; P={}
    for i in range(K):
        for j in range(i+1): P.setdefault(cls(NS[i],NS[j]),[]).append((i,j))
    S=[]
    for c in cls_:
        q=P[c]; L=lambda i,j:LAD[c][lev[i,j]]; w=np.array([g.count(L(i,j)[0])[i]*g.count(L(i,j)[9] if len(L(i,j))>9 else L(i,j)[0])[j] for i,j in q],float)
        for z in rg.choice(len(q),n,replace=False,p=w/w.sum()):
            i,j=q[z]; st=setting(NS[i],NS[j],int(lev[i,j])); f,na,nu,ns,DM,PN,mo=st[:7]; D2,P2,h=st[7:10] if len(st)>9 else (DM,PN,f); A,oa=g.cells(f); B,ob=g.cells(h); a=int(rg.integers(oa[i],oa[i+1])); b=int(rg.integers(ob[j],ob[j+1])); X,Y=A[a],B[b]
            sx=Strings([X],na,nu,ns,int(mo=='F'),P=PN,DM=DM); sy=Strings([Y],na,nu,ns,int(mo=='F'),P=P2,DM=D2); m='A' if mo=='F' else mo; U,V=prod(sx,spec(sx,[0],0,m),1,spec(sy,[0],1,m),1); U,V=U[0,0].numpy(),V[0,0].numpy(); cp=(float(cap(sx,[0])[0]),float(cap(sy,[0])[0]))
            pos=lambda i,x:float(np.clip((x-NS[i])/(NS[i+1]-NS[i]),0,1)); T=d['TT'][i:i+2,j:j+2].numpy().astype(float); R=d['Z'][i,j].numpy(); mp=int(d['SM'][i,j]); px=[pos(i,v) for v in X]; py=[pos(j,v) for v in Y]
            if mp>1: lo=lambda p:int(np.clip(np.floor(p[0]*mp+1e-4),0,mp-1)); R=d['SZ'][int(d['SX'][i,j])+lo(px)*mp+lo(py)].numpy()
            tb=np.stack([[(1-x)*(1-y)*T[0,0]+x*(1-y)*T[1,0]+(1-x)*y*T[0,1]+x*y*T[1,1] for y in py] for x in px])
            S.append(dict(c=c,i=i,j=j,l=int(lev[i,j]),st=st,X=X,Y=Y,U=U,V=V,cap=cp,tb=tb,R=R))
    pickle.dump(S,open(G_+name+'.pkl','wb')); print(len(S),'samples')
fx=lambda v:round(v*2**28)
def rc(X): a,b=max(1,fx(X[0])),fx(X[1]); r=(b-a+1)//2; return a+r,max(1,r)
def jobs(name,tag,conf,parts=4):
    S=pickle.load(open(G_+name+'.pkl','rb')); L=[]
    for n,s in enumerate(S):
        for x in conf(s): bx,by,form,k,K,U,ku=x[:7]; L.append(' '.join(map(str,[n,G_+'B'+bx+'.txt',G_+'B'+by+'.txt',form,k,K,U,ku,*rc(s['X']),*rc(s['Y']),*x[7:]])))
    for p in range(parts): open(G_+f'{tag}.{p}','w').write('\n'.join(L[p::parts]))
def read(tag,parts=4):
    for p in range(parts):
        J=open(G_+f'{tag}.{p}').read().split('\n'); O=open(G_+f'{tag}.{p}.out').read().split('\n'); o=0
        for z in J:
            z=z.split()
            if o>=len(O) or not O[o]: print('missing',z[:8]); break
            h=O[o].split(); o+=1
            if h[1]!='ok': yield z,h,None; continue
            yield z,h,np.array([[int(v) for v in O[o+r].split()] for r in range(4)],float); o+=4
def up2(a,n): idx=np.arange(1025)*n/2048; lo=np.floor(idx).astype(int); f=idx-lo; return (1-f)*a[...,lo%n]+f*a[...,(lo+1)%n]
def evalu(name,tag):
    S=pickle.load(open(G_+name+'.pkl','rb')); rows=[]
    for z,h,t in read(tag): rows.append((int(z[0]),z,h,t))
    for k,z,h,t in sorted(rows,key=lambda r:r[0]):
        s=S[k]; nm=z[1].split('/B')[-1][:-4]+'|'+z[2].split('/B')[-1][:-4]+' n%d K%s U%s v%s'%(2**int(z[4]),z[5],z[6],z[12] if len(z)>12 else 0)
        if t is None: print(s['c'],s['st'],'r %.4f %.4f'%(s['X'][0],s['Y'][0]),nm,*h[1:]); continue
        n=2**int(z[4]); u=60000.*int(z[7])/2**60/(n*int(z[6])**2); t=t.reshape(2,2,n)*u; c=np.array([float(h[8])*u,float(h[9])*u]); L=up2(t,n); U=s['U']; V=s['V']; cu=min(s['cap']); lin=lambda v:(v[...,1:]+v[...,:-1])/2
        LL=np.minimum(lin(L),c[:,None,None]); EE=np.minimum(lin(U)+V[:,None,:],cu); TT=lin(s['tb'])+s['R']; d=(LL-TT).max((0,1))
        print('%s l%d %s r %.4f s %.4f | %s range %s | tables %.2f, Lean - tables mean %.2f max %.2f, raise room %.2f | Lean above T: share %.2f, mean %.2f, max %.2f | caps %.1f %.1f | ms %s %s bound %s prod %s'%(s['c'],s['l'],s['st'],s['X'][0],s['Y'][0],nm,h[2],EE.mean(),(LL-EE).mean(),(LL-EE).max(),(TT-EE).mean(),(d>.005).mean(),np.maximum(0,d).mean(),d.max(),c.max(),cu,*h[3:7]))
if __name__=='__main__':
    if sys.argv[1]=='prep': samples(sys.argv[2],sys.argv[3].split(','),int(sys.argv[4]))
    else: evalu(sys.argv[2],sys.argv[3])
