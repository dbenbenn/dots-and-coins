"""ca.py : settings of the class CA (r >= 4, s < .3): mean and largest raise-free bound at r, s for each setting"""
import sys; sys.path[:0]=['box/tab']; from grid import *; torch.set_num_threads(4)
rs=[4.6,9.32,19.25,37.1]; ss=[.0015,.005,.03,.12,.25]
for st in [(2,512,16,1,4,8),(2,512,16,1,4,8,8,4),(2,512,32,2,4,8,8,4),(1,512,16,1,4,8,8,4),(1,512,16,2,4,8,8,4),(1,1024,32,2,5,4,8,4)]:
    f=st[0]; c=lambda x:[(max(1e-5,v-h0(v)*f/2),v+h0(v)*f/2) for v in x]; t=time.time(); Z=Strings(c(rs),*st[1:4],1,P=st[5],DM=st[4]); Y=Strings(c(ss),*st[1:4],1,P=st[-1],DM=st[-2]); M,L=Z.bound(range(4),Y,range(5)); v=(M.amax((2,3))+L); print(st,'%.0fs'%(time.time()-t)); print('  mean',v.mean(-1).numpy().round(2).tolist()); print('  max ',v.amax(-1).numpy().round(1).tolist(),flush=True)
