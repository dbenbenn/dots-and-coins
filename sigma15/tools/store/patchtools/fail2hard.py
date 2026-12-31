"""fail2hard.py FAIL.npz OUT.hard.npz [N 400] : random triangles inside the failing boxes of diag.py, and near them"""
import sys,numpy as np
z=np.load(sys.argv[1]); N=int(sys.argv[3]) if len(sys.argv)>3 else 400; g=np.random.default_rng(3); O=[]
for l,h in zip(z['lo'],z['hi']):
    u=l+(h-l)*g.random((N*20,3)); s=np.sort(u,1); w=(s[:,2]<=s[:,0]+s[:,1])&(s[:,0]>1e-6); O.append(u[w][:N])
O=np.concatenate(O); np.savez(sys.argv[2],C=np.round(O,9)); print(len(O))
