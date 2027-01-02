"""merge.py K fit.npz z0 z1 out.npz: one merged cell [z0, z1] from the nodes z0 and z1 of a fit (the nodes between are dropped);
allowed at both nodes = the smallest allowance of the cells of allow.json in [z0, z1] and of the outer neighbor cell of each node."""
from polish import *
if __name__=='__main__':
    K,fn,z0,z1,out=sys.argv[1],sys.argv[2],float(sys.argv[3]),float(sys.argv[4]),sys.argv[5]; Z=np.load(fn)
    ix=[int(abs(Z['z']-z).argmin()) for z in (z0,z1)]; assert abs(Z['z'][ix]-[z0,z1]).max()<1e-6
    inner=min(c[2] for c in cells(K,z0,z1)); al=[min(inner,Z['allowed'][ix[0]]),min(inner,Z['allowed'][ix[1]])]
    print('merged [%.7f, %.7f]: allowance of the inner cells %.3f; allowed at the nodes before %s, now %s'%(z0,z1,inner,Z['allowed'][ix].round(3),np.round(al,3)))
    np.savez(out,a=Z['a'][ix],z=Z['z'][ix],mean=Z['mean'][ix],allowed=np.array(al),left=Z['left'][ix],p=np.zeros((0,5)),g=np.zeros(0),Q=Z['Q'][ix],M=Z['M'][ix])
