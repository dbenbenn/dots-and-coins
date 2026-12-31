"""teng.py : the engine eng.cpp against Strings.bound: largest difference of the values at the nodes and angle cells of T, for several settings and modes; and times"""
import sys,time; sys.path[:0]=['box/tab']; import gram2; from gram2 import *; from nodes import up; from grid import upc
c=[(5.0,5.004),(2.0,2.002),(3.46,3.47),(.3,.303),(1.2,1.21),(7.0,7.01),(4.1,4.11)]; g=[(5.196,5.2),(.01,.0102),(2.002,2.004),(3.5,3.51),(.9,.91)]
for st in [(1024,32,2),(512,16,1),(256,32,2),(2048,16,2),(4096,8,1),(64,64,3)]:
    for mo in 'FAP':
        far=int(mo=='F'); X=Strings(c,*st,far,P=4,DM=4); Y=Strings(g,*st,far,P=4,DM=4); m,l,e,q=X.bound(range(7),Y,range(5),mode='A' if far else mo); U0=up(m+l[:,:,None,None]); V0=upc(e+q[:,:,None]); mo_='A' if far else mo; U,V=prod(X,spec(X,range(7),0,mo_),7,spec(Y,range(5),1,mo_),5)
        print(st,mo,'largest difference nodes %.1e cells %.1e, largest value %.1f'%((U-U0).abs().max(),(V-V0).abs().max(),U0.abs().max()),flush=True)
c=[(5.0+i*.004,5.004+i*.004) for i in range(48)]; Z=Strings(c,1024,32,2,0,P=8,DM=5); [spec(Z,range(2),k,'A') for k in (0,1)]
for _ in range(3): t=time.time(); X,Y=spec(Z,range(48),0,'A'),spec(Z,range(48),1,'A'); t1=time.time(); prod(Z,X,48,Y,48); print('48 x 48 cells: spectra %.2f s, products %.2f s with %d threads (bound: 4.7 s)'%(t1-t,time.time()-t1,TH))
