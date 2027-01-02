from ridge import *
T=np.load('/tmp/one/TS_4096.npy'); N1=4096; bins={}
rng=np.random.default_rng(5); ia,ib=np.nonzero(T>-1e8); sel=rng.integers(0,len(ia),20000); near=np.nonzero(ia<N1//10)[0]; 
for nm,idx in (('all',sel),('near',near[rng.integers(0,len(near),6000)])):
    e=np.array([T[ia[i],ib[i]]-brute(ia[i]/N1+1e-7,ib[i]/2/N1+1.3e-7,20000)[0] for i in idx[:6000]]); R=np.hypot(ia[idx[:6000]]/N1,ib[idx[:6000]]/2/N1*3**.5)
    print(nm,'T-F mean %.4f med %.4f 90%% %.3f 99%% %.3f max %.2f'%(e.mean(),np.median(e),*np.quantile(e,(.9,.99)),e.max()))
    if nm=='near':
        for lo,hi in ((0,.008),(.008,.012),(.012,.02),(.02,.03),(.03,.05),(.05,.1)): s=(R>=lo)&(R<hi); print(lo,hi,s.sum(),e[s].mean().round(3),e[s].max().round(2))
