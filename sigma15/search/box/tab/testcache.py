"""testcache.py OUT.npz : raises of a few pairs of T cells at four settings, for comparing versions and cache limits of gram.py (CACHE, CACHEMAX, CHUNK, MAXB, KEEPFREE, REMOTE from the environment)"""
import sys,os; sys.path[:0]=['box/tab']; from grid import *
NS=np.load('box/tab/g1/NS.npy'); g=Grid(NS); g.TT=torch.load('box/tab/g1/TT.pt',mmap=True).clone().contiguous(); R={}; f=lambda x:int(np.searchsorted(NS,x,'right')-1)
T=[((1,512,16,1,6,4),[(2.3,1.1),(2.3,2.05),(3.1,1.1),(3.1,2.9)],2),((1,256,32,4,6,4),[(1.2,.1),(2.5,.2),(3.1,.1)],1),((2,1024,8,1,4,8,6,4,.5),[(6.2,3.),(7.1,3.),(7.1,2.2)],1),((2,1024,8,1,4,8,4,8,1),[(9.2,6.),(8.1,8.05),(12.,6.)],1)]
for n,(st,p,m) in enumerate(T): g.raises(st,sorted({(max(f(a),f(b)),min(f(a),f(b))) for a,b in p}),lambda i,j,v:R.__setitem__('%d_%d_%d'%(n,i,j),v.numpy()),m=m)
np.savez(sys.argv[1],**R); print(len(R),'pairs')
