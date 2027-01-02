"""lim.py: true limit (mean over torus x angle) of J and E pair terms against the linear interpolation of data/t02.npz that defines the allowances"""
from lift3 import *; T=np.load(H+'/../data/t02.npz'); tz,o=T['z'],T['o']; fj=2*(o[:,0]+o[:,1])+o[:,2]+o[:,3]; fe=o[:,0]+o[:,1]
def tab(z,single): return np.interp(z,tz,fe if single else fj)
if __name__=='__main__':
    for z in [.25,.275,.3,.325,.35,.375,.4,.425,.45,.475,.5,.525,.55,.57,1.43,1.445,1.46,1.464,1.475,1.5,1.53,1.56,1.99,1.992,1.995,1.997,1.9985,1.999,1.9995,1.9999,1.99999,2.0,2.0005,2.0025,2.005,2.01,2.02,2.03]:
        a=grid(72,144,z,0,0,0,1440,0).mean(); e=grid(72,144,z,0,0,0,1440,1).mean(); print('z %.5f  J limit %.3f table %.3f diff %+.3f | E limit %.3f table %.3f diff %+.3f'%(z,a,tab(z,0),a-tab(z,0),e,tab(z,1),e-tab(z,1)),flush=True)
