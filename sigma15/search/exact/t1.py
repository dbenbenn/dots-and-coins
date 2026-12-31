import sys; sys.path[:0]=['exact','box','.']; from pair import *; from fastv import D_; import time
torch.set_num_threads(4)

nu=16
for r in (.05,.7,2.004,3.47,7.3,20.1,45.):
    c=cell(r,h0(r)); na=1024
    for b in (3,15):
        u=(np.pi/6*b/nu,np.pi/6*(b+1)/nu); o=[]
        for nm,kw in (('truth',dict(K=(16,4),P=32,DM=4,SF=0.)),('fine',dict(K=(8,2),P=16,DM=6)),('mid',dict(K=(4,2),P=8,DM=5)),('low',dict(K=(2,1),P=4,DM=4))):
            t=time.time(); X,wt=strings(c,*u,na,**kw); o.append('%s dl %.2f rs %.3f w %.1f nn %.1f (%d/%d, %.0fms)'%(nm,X['dl'].sum(),X['rs'].sum(),X['w'].sum(),X['nn'].sum(),*X['info'],(time.time()-t)*1e3))
        print(r,b,'; '.join(o),flush=True)
