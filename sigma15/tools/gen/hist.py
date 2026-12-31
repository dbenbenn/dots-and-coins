import numpy as np,sys
for f in sys.argv[1:]:
    L=open(f'B{f}.txt').read().split('\n'); nb=len(L)-2; e=[];w=[];c=[]
    for s in L[2:]:
        a=list(map(int,s.split()))
        for i in range((len(a)-4)//21): p=a[4+21*i:25+21*i]; e.append(float(p[6])); w.append(p[20]/65536/nb); c.append(p[4]+p[5]==0)
    e,w,c=map(np.array,(e,w,c)); print(f,len(w),'pieces; weighted mean eY %.0f; blobs %d weight %.4f contrib %.0f'%(w@e,c.sum(),w[c].sum(),w[c]@e[c])); 
    for lo,hi in ((0,10),(10,1e2),(1e2,1e3),(1e3,1e4),(1e4,8e4),(8e4,3e5),(3e5,1e7)): m=(e>=lo)&(e<hi)&~c; print('   others %g-%g: n %d weight %.4f contrib %.0f'%(lo,hi,m.sum(),w[m].sum(),w[m]@e[m]))
