"""limtab.py: writes data/pair-limits.npz (z, E, J): limits of the pair terms (r -> infinity), mean of the exact values over torus x angle; dense in the windows, graded at z = 2 (square root singularity below 2)"""
from lift3 import *
g=np.arange; zs=np.unique(np.r_[g(.24,.5801,.005),g(1.42,1.5701,.0025),1.732,g(1.985,2.0351,.0025),2-np.array([1e-6,1e-5,3e-5,1e-4,2e-4,4e-4,7e-4,1e-3,1.5e-3,2e-3,3e-3,4e-3,6e-3])].round(7)); o=[]
for z in zs: o.append([grid(96,192,z,0,0,0,1440,s).mean() for s in (1,0)])
o=np.array(o); np.savez(H+'/../data/pair-limits.npz',z=zs,E=o[:,0],J=o[:,1])
from lim import tab
for w,(a,b) in dict(J1=(.25,.57),J2=(1.43,1.56),J3=(1.99,2.03),E1=(1.45,1.48),E2=(1.99,2.01)).items(): s=(zs>=a-1e-9)&(zs<=b+1e-9); e=w[0]=='E'; d=(o[:,0 if e else 1]-tab(zs,e))[s]; print(w,'true - table: max %+.3f at z %.4f, min %+.3f at %.4f, mean %+.3f'%(d.max(),zs[s][d.argmax()],d.min(),zs[s][d.argmin()],d.mean()))
