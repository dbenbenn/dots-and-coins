"""timing.py r f na nu ns : seconds for the strings of one cell of distances (X = fixed partner, Y = turned partner), from 2 bins (one in the middle, the last), scaled to nu bins"""
import os,sys,time; sys.path[:0]=['exact','box','.']; os.environ['LIBR']='units'; os.environ['TH']='1'
from pair import *
LIB.settol(d(1e-3)); LIB.setmask(31); r,f=map(float,sys.argv[1:3]); na,nu,ns=map(int,sys.argv[3:6]); c=cell(r,f*h0(r)); B=[nu//2,nu-1] if nu>2 else list(range(nu)); t=[]; u=0
for g in (strings,strings2):
    t0=time.time()
    for b in B: X,_=g(c,np.pi/6*b/nu,np.pi/6*(b+1)/nu,na,ns=ns,K=(1,1),P=4,DM=6); u+=X['info'].sum()
    t.append((time.time()-t0)*nu/len(B))
print(sys.argv[1:],'X %.2fs Y %.2fs per cell (scaled), %d ends in %d bins'%(*t,u,len(B)),flush=True)
