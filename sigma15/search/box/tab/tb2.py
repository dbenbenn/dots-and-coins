"""tb2.py N "(f,na,nu,ns)" MODES [SEED] : the bound of gram2.py (all products of a mode) at random distances and all angles of random cells against the pair term itself: main part of gram.py on cells of width 1e-7 at 4096 angles, 48 x 6 pieces, with its own losses as error bar.
Prints per mode the smallest (bound - true value) and (bound - (true value - error)); for modes that drop products the bound must still be above the whole term (mode A)."""
import sys,os; A=sys.argv; import numpy as np,torch,gram,gram2; from gram import cell,h0; torch.set_num_threads(int(os.environ.get('TH','3'))); N=int(A[1]); f,na,nu,ns=eval(A[2]); rng=np.random.default_rng(int(A[4]) if len(A)>4 else 0); sp=[2,3.4641,4,5.2915,1.4,.5,.2,6.9282]
P=[]
for i in range(N): r,s=[(float(rng.choice(sp))*(1+1e-3*rng.normal()) if rng.random()<.6 else float(np.exp(rng.uniform(np.log(.05),np.log(12))))) for _ in range(2)]; P.append((cell(r,h0(r)*f),cell(s,h0(s)*f)))
Z=gram2.Strings([c for p in P for c in p],na,nu,ns,0,P=8,DM=6); q=rng.uniform(0,1,(N,2)); X=[c[0]+t*(c[1]-c[0]) for p,t2 in zip(P,q) for c,t in zip(p,t2)]; Y=gram.Strings([(x,x+1e-7) for x in X],2048,32,4,0,P=1,DM=6)
for mo in A[3]:
    w=[]
    for i in range(N):
        M,L=Y.bound([2*i],Y,[2*i+1]); t,e=M[0,0,0,0].numpy(),L[0,0].numpy(); m,l,ec,lc=Z.bound([2*i],Z,[2*i+1],mode=mo); a,b=q[i]; n=m[0,0]+l[0,0]; u=torch.stack([n[p,r] for p in (0,1) for r in (0,1)]).numpy(); ce=(ec[0,0]+lc[0,0]).numpy()          # [2, cells]
        wt=[(1-a)*(1-b),(1-a)*b,a*(1-b),a*b]; k=np.arange(len(t)-1); x=k*(na/2048); c=np.minimum(x.astype(int),na//2-1); h=x-c; B=sum(wt[j]*((1-h)*u[j][c]+h*u[j][c+1]) for j in range(4))+(1-a)*ce[0][c]+a*ce[1][c]; w.append(((B-t[k]).min(),(B-t[k]+e[k]).min(),(B-t[k]).mean(),e.mean()))
    w=np.array(w); print(A[2],mo,'least bound - value %.3f, least with the error bar %.3f; mean slack %.2f (mean error bar %.2f); pairs with bound below value %d'%(w[:,0].min(),w[:,1].min(),w[:,2].mean(),w[:,3].mean(),(w[:,0]<0).sum()),flush=True)
