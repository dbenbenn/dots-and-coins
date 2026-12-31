"""cal.py r,s n,nu,ns,f ... : mean loss over the angle of this folder's bound at a cell pair centered at (r, s), by term, to compare with exact/int/loss2.py (same cells)"""
import sys; sys.path[:0]=['box/tab']; from gram import *; torch.set_num_threads(4); r,s=map(float,sys.argv[1].split(',')); 
for a in sys.argv[2:]:
    n,nu,ns=map(int,a.split(',')[:3]); f=float(a.split(',')[3]); c=[(x-h0(x)*f/2,x+h0(x)*f/2) for x in (r,s)]; Z=Strings(c,n,nu,ns,int(max(r,s)>=4),P=4,DM=6); M,L=Z.bound([0],Z,[1],parts=True); print(sys.argv[1],a,'loss %.2f'%sum(float(v.mean()) for v in L.values()),{k:round(float(v.mean()),2) for k,v in L.items()},flush=True)
