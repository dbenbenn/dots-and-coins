"""near.py "r,s ..." : bound for near pairs (mean over the angle, corner maximum, mode of grid.py), by term, for several settings"""
import sys; sys.path[:0]=['box/tab']; from grid import *; torch.set_num_threads(4); P=[tuple(map(float,a.split(','))) for a in sys.argv[1].split()]
for st in [(.5,512,64,6,6,4),(.5,1024,64,6,6,4),(.5,1024,16,2,6,4),(.5,1024,32,2,7,4),(.5,1024,32,2,8,4),(.25,512,64,6,6,4),(.25,1024,16,2,6,4),(.25,1024,32,2,8,4),(.125,1024,32,2,8,4)]:
    f=st[0]; c=[(v-h0(v)*f/2,v+h0(v)*f/2) for p in P for v in p]; t=time.time(); Z=Strings(c,*st[1:4],0,P=st[5],DM=st[4]); o=[]
    for k,(r,s) in enumerate(P): M,L=Z.bound([2*k],Z,[2*k+1],mode=mode(r,s),parts=True); o.append('%.2f = %.2f + '%(float((M.amax((2,3))+sum(L.values())).mean()),float(M.amax((2,3)).mean()))+' '.join('%s %.2f'%(a,float(v.mean())) for a,v in L.items()))
    print(st,'%.0fs'%(time.time()-t),*o,sep='\n    ',flush=True)
