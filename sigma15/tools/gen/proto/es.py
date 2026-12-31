"""es.py prep TAG : jobs; es.py show TAG NAME... : mean dl and rs per tile, Lean against strs2"""
import sys,ctypes,os; import numpy as np; os.chdir('/home/claude/claude/disk42-search/fifteen'); G='/tmp/sigma15-native/gen/'
C={'far':[('16_1_4_1',1024,17.8,.016,0,3),('16_1_4_1',1024,10.57,.016,0,3),('16_1_4_1',1024,6.24,.008,0,4),('32_2_2_1',2048,3.0,.008,1,4),('32_2_2_1',2048,1.4,.0038,1,5),('32_2_2_1',1024,.411,.002,1,6)],
 'near':[('64_6_1_1',512,.2,.001,1,6),('64_6_1_1',512,.1,.0005,1,6),('64_6_1_1',512,.0245,.00025,1,6),('64_6_1_1',512,.0029,.0001,1,8),('64_12_1_1',256,.0016,.0001,1,8)]}
m_={'16_1_4_1':'16_1_2_2f16e45','32_2_2_1':'32_2_1_2f16e45','64_6_1_1':'64_6_1_1f16e45','64_12_1_1':'64_12_1_1f16e45'}
for k in ('far','near'): C[k+'F']=[(m_[x[0]],)+x[1:] for x in C[k]]
def tab(b,n,r,h,A,DM):
    L=ctypes.CDLL('box/tab/strs2.so'); P=lambda a:a.ctypes.data_as(ctypes.c_void_p); d=ctypes.c_double; nu,ns=map(int,b.split('_')[:2]); L.settol(d(1e-3)); D={}
    for bn in range(nu):
        o=np.zeros((2000,2),np.int32); k=L.nslist(bn,nu,ns,1-A,P(o)); z=np.zeros((k,13,n),np.int16); w=np.zeros(k); L.cellstr(d(r),d(r+h),bn,nu,n,ns,1-A,8,DM,11,P(z),P(w))
        for i in range(k): D[int(o[i,1]),bn,int(o[i,0])]=((z[i,2]-.5*(z[i,2]>0)).mean()/2048,z[i,5].mean()/2048,w[i])
    return D
if __name__=='__main__':
    T=sys.argv[2]; J=C[T]
    if sys.argv[1]=='prep':
        for p in range(4): open(G+f'proto/{T}.{p}','w').write('\n'.join(f'{G}B{b}.txt {n} {round((r+h/2)*2**28)} {round(h/2*2**28)} {A}' for b,n,r,h,A,_ in J[p::4]))
    else:
        O={(N,p):open(G+f'proto/{T}.{p}.{N}').read().split('\n') for N in sys.argv[3:] for p in range(4)}
        for i,(b,n,r,h,A,DM) in enumerate(J):
            D=tab(b,n,r,h,A,DM); W=sum(x[2] for k,x in D.items() if k[2]==1)
            for a in ((1,0) if A else (1,)):
                W=sum(x[2] for k,x in D.items() if k[2]==a); m=lambda q:sum(x[q]*x[2] for k,x in D.items() if k[2]==a)/W*n
                s=f'{b} n {n} r {r} {"DN"[a]}: tables dl {m(0):.2f} rs {m(1):.2f}'
                for N in sys.argv[3:]:
                    l=(O[N,i%4]+['']*9)[i//4].split()
                    if not l or l[0]=='refused': s+=f' | {N} refused'; continue
                    X={tuple(map(int,q.split(',')[:3])):[float(v)/4096 for v in q.split(',')[3:]] for q in l[1:]}; f=lambda q:sum(X[k][q]*x[2] for k,x in D.items() if k[2]==a and k in X)/W; s+=f' | {N} {f(0):.2f} {f(1):.2f} ({l[0]} ms)'
                print(s,flush=True)
