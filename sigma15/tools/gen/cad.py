import sys; sys.path[:0]=['/tmp/sigma15-native/gen']; from cmpb import *
lev=np.maximum(np.load(D+'/lev.npy'),0); NS=np.load(D+'/NS.npy'); g=Grid(NS); K=g.K
for c in ('CA','A0','AA','DE'):
    R={}
    for i in range(K):
        for j in range(i+1):
            if cls(NS[i],NS[j])==c:
                l=int(lev[i,j]); st=setting(NS[i],NS[j],l); n=g.count(st[0])[i]*g.count(st[9] if len(st)>9 else st[0])[j]; R.setdefault(l,[0,0]); R[l][0]+=1; R[l][1]+=n
    print(c,{k:(LAD[c][k],v) for k,v in sorted(R.items())})
