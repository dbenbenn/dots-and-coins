"""minm.py CLASS SETTINGS : loss of every mode, and of the smallest of several modes per angle cell (as ladt.py)"""
import sys,os,time; sys.path[:0]=['box/tab']; A=sys.argv; import numpy as np,torch,gram; from gram2 import *; from grid import upc; from nodes import up; torch.set_num_threads(int(os.environ.get('TH','2')))
PR={'A0':[(.0105,.004),(.004,.0015),(.011,.0108)],'AA':[(.2,.1),(.28,.27),(.05,.004),(.1,.03)],'BA':[(2.01,.1),(3.46,.02),(1.46,.25),(.7,.004),(2.0,.004)],'CA':[(5.29,.1),(4.02,.02),(6.93,.25),(12.1,.004),(5.21,.004)],'BB':[(2.005,2.001),(3.46,2.01),(3.45,3.44),(1.46,.72),(3.3,.5)],'CB':[(5.29,3.46),(5.99,2.01),(4.02,3.99),(7.2,.5),(4.0,2.0)],'CC':[(5.2,5.19),(6.92,4.01),(9.1,7.2),(5.29,5.98),(12.,8.)]}[A[1]]
R=gram.Strings([(x,x+1e-7) for p in PR for x in p],2048,32,2,0,P=1,DM=6); ref=[R.bound([2*i],R,[2*i+1])[0][0,0,0,0] for i in range(len(PR))]
for st in eval(A[2]):
    f,na,nu,ns,DM,PN=st[:6]; X=Strings([cell(p[0],h0(p[0])*f) for p in PR],na,nu,ns,0,P=PN,DM=DM); Y=Strings([cell(p[1],h0(p[1])*f) for p in PR],na,nu,ns,0,P=PN,DM=DM); D={}
    for mo in 'FPQA':
        D[mo]=[]
        for i in range(len(PR)): m,l,e,c=X.bound([i],Y,[i],mode=mo); u=up((m[0,0]+l[0,0]).amax((0,1))); z=torch.maximum(u[1:],u[:-1])+upc((e[0,0].amax(0)+c[0,0])); r=torch.maximum(ref[i][1:],ref[i][:-1]); D[mo].append((z-r).numpy())
    D['PA']=[np.minimum(a,b) for a,b in zip(D['P'],D['A'])]; D['FA']=[np.minimum(a,b) for a,b in zip(D['F'],D['A'])]; D['all']=[np.min([D[q][i] for q in 'FPQA'],0) for i in range(len(PR))]
    for k,v in D.items(): print(st,k,'mean %.2f 90%% %.2f max %.2f'%tuple(np.mean([(x.mean(),np.percentile(x,90),x.max()) for x in v],0)),flush=True)
