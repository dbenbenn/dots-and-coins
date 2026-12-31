"""depth.py : splitting depth of the regions: arcs visited per cell (strs2, bins sampled) and loss of the far bound, mean over the angle"""
import sys; sys.path[:0]=['box/tab']; from gram2 import *; torch.set_num_threads(4); FL.cellstr.restype=ctypes.c_long; FL.cellstr.argtypes=[d,d]+[ctypes.c_int]*8+[ctypes.c_void_p]*2
for r,s in ((14,12.17),(26,25),(50.2,48)):
    for f,na,nu in ((1,1024,16),(.5,1024,16),(1,1024,8)):
        for DM in (1,2,3,4):
            a,b=cell(r,f*h0(r)); buf=np.zeros(200*NF*na,np.int16); w=np.zeros(1000); q=sum(FL.cellstr(a,b,k,nu,na,1,1,8,DM,11,P_(buf),P_(w))*4 for k in range(1,nu,4)); Z=Strings([(a,b),cell(s,f*h0(s))],na,nu,1,1,P=8,DM=DM); m,e,L=Z.bound([0],Z,[1],parts=True); print((r,s),(f,na,nu,DM),'visits %.0fk'%(q/1e3),'loss %.2f:'%sum(float(v.mean()) for v in L.values()),' '.join('%s %.2f'%(k,float(v.mean())) for k,v in L.items()),flush=True)
