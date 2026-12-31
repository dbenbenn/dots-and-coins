"""pcs.py : regions x arcs that strs2 visits per cell (all bins), by distance and setting, as a measure of the checker's work"""
import sys; sys.path[:0]=['box/tab']; from gram2 import *; FL.cellstr.restype=ctypes.c_long; FL.cellstr.argtypes=[d,d]+[ctypes.c_int]*8+[ctypes.c_void_p]*2
for r in (.5,2.5,9,14,30,50):
    o=[]
    for f,na,nu,ns,far,DM,PN in ((2,1024,16,1,1,4,8),(1,1024,16,1,1,4,8),(.5,1024,16,1,1,4,8),(.5,1024,16,1,1,5,8),(.5,1024,32,2,0,5,8),(.25,1024,32,2,0,6,8)):
        a,b=cell(r,f*h0(r)); buf=np.zeros(200*NF*na,np.int16); w=np.zeros(1000); q=0
        for k in range(0,nu,4): q+=FL.cellstr(a,b,k,nu,na,ns,far,PN,DM,11,P_(buf),P_(w))*4
        o.append('%s %.0fk'%((f,na,nu,ns,DM),q/1e3))
    print('r = %g:'%r,'; '.join(o),flush=True)
