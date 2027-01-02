"""mkF.py Na Nb: values (tiny cells) of s, b at the midpoints of the grid Na x Nb of [0,1]^2 (PQ) -> /tmp/one/F_Na_Nb.npz"""
import sys; sys.path.insert(0,'/home/claude/claude/disk42-search/fifteen/rotlat/one'); from cells_ import *; import time
src=open(H+'/cells.cpp').read()
Na,Nb=int(sys.argv[1]),int(sys.argv[2]); t=time.time(); os.makedirs('/tmp/one',exist_ok=True)
S=np.zeros((Na,Nb),np.float32); B=S.copy(); n=Lc.gridp(Na,Nb,d(1e-8),d(1e-8),Pt(W),d(3e-4),d(3e-5),15,Pt(S),Pt(B)); print('means',S.mean(),B.mean(),'max',S.max(),B.max(),time.time()-t,'s'); np.savez('/tmp/one/F_%d_%d.npz'%(Na,Nb),S=S,B=B)
