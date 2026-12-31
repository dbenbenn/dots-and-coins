"""est.py [G] [ceil|p2] : thread hours of one pass of drive.py by set, with the measured string times at the true distances: files = blocks G x G (G may be "GcxGe"); cells in every part of a T cell; strips (e = -1) apart"""
import sys,json,collections; sys.path[:0]=['lean/native/store']
import numpy as np, rule
D='/tmp/sigma15-native/gen/plan'; NS=np.load('box/tab/g3/NS.npy'); lev=np.load('box/tab/g3/lev.npy'); ix=np.fromfile(D+'/ix.bin',np.uint32); N=548
G=sys.argv[1] if len(sys.argv)>1 else '16'; G=tuple(map(int,G.split('x'))) if 'x' in G else (int(G),)*2; mode=sys.argv[2] if len(sys.argv)>2 else 'p2'; ONE=len(sys.argv)>3
sp=lambda c,e:int(ix[c*(c+1)//2+e]&255) if not ONE else 1; ce=(lambda x:2**max(0,int(np.ceil(np.log2(x)-1e-6)))) if mode=='p2' else (lambda x:max(1,int(np.ceil(x-1e-6)))); B=collections.defaultdict(lambda:[set(),set(),0.])
def S(nm,r,ro):
    c,l=rule.INFO[nm]; u=rule.LAD[c][l]; o=rule.opt(c,l); f,h=rule.steps(c,l); return rule.sec(r,rule.parts(c,l,(f,h)[ro],ro),u[1],u[2],u[3],u[6],o['K'],o['tol']).sum()/3600
for c in range(N):
    for e in range(c+1):
        nm,hx,hy=rule.choose(NS[c],NS[e],int(lev[c,e]),c,e); s=sp(c,e); nx=ce((NS[c+1]-NS[c])/s/hx); ny=ce((NS[e+1]-NS[e])/s/hy); b=B[nm,c//G[0],e//G[1]]; b[0].add((c,s,nx)); b[1].add((e,s,ny)); u=rule.LAD[rule.INFO[nm][0]][rule.INFO[nm][1]]; t=rule.T[u[1]]; b[2]+=nx*ny*(s*(s+1)//2 if c==e else s*s)*(rule.jobs(u[2],u[3],u[6])*t[0]+t[1])/3.6e9
A=collections.defaultdict(lambda:np.zeros(3))
for (nm,_,_),b in B.items(): A[nm]+=[1,b[2],sum(s*n*S(nm,NS[c],0) for c,s,n in b[0])+sum(s*n*S(nm,NS[c],1) for c,s,n in b[1])]
print(' '.join('%s %d:%.0f+%.0f'%(k,*A[k]) for k in sorted(A))); t=sum(A.values()); print(G,mode,'parts ignored' if ONE else '','files %d products %.0f strings %.0f'%tuple(t))
