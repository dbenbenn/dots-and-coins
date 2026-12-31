import sys,json,collections; sys.path[:0]=['lean/native/store']
import numpy as np, rule
D='/tmp/sigma15-native/gen/plan'; NS=np.load('box/tab/g3/NS.npy'); lev=np.load('box/tab/g3/lev.npy'); ix=np.fromfile(D+'/ix.bin',np.uint32); N=548; print(len(ix))
sp=lambda c,e:int(ix[c*(c+1)//2+e]&255); A=collections.defaultdict(lambda:np.zeros(6)); H=collections.Counter()
p2=lambda x:2**max(0,int(np.ceil(np.log2(x)-1e-6))); ce=lambda x:max(1,int(np.ceil(x-1e-6)))
for c in range(N):
    for e in range(c+1):
        nm,hx,hy=rule.choose(NS[c],NS[e],int(lev[c,e]),c,e); s=sp(c,e); w,v=NS[c+1]-NS[c],NS[e+1]-NS[e]; k=(s+1)/2/s if c==e else 1; H[nm,s]+=1
        q=np.array([p2(w/s/hx)*p2(v/s/hy)*s*s,ce(w/s/hx)*ce(v/s/hy)*s*s,ce(w/hx)*ce(v/hy),s*s,1])*k; u=rule.LAD[rule.INFO[nm][0]][rule.INFO[nm][1]]; t=rule.T[u[1]]; A[nm][:5]+=q/1e6; A[nm][5]=1e6*(rule.jobs(u[2],u[3],u[6])*t[0]+t[1])/3.6e9
print('set: M pairs with powers of 2 in every part | ceil in every part | ceil, parts ignored | parts only || product hours of the three')
T=np.zeros(3)
for k in sorted(A): a=A[k]; print(k,'%8.2f %8.2f %8.2f %8.2f || %7.1f %7.1f %7.1f'%(*a[:4],*a[:3]*a[5]),{s:n for (x,s),n in sorted(H.items()) if x==k}); T+=a[:3]*a[5]
print(T)
