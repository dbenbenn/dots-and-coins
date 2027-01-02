"""margin.py c.npz.. : sup over r >= 56 and phi of S(r)+S(r')+P (or S(r)+P for one corner, name contains 'e') with part B's series data/one-series.txt, against the allowed value
(J: 11.06 + table + 3; E: 6.91 + table + .6, table = interpolation of data/t02.npz). 'left' is what remains for the cells and for the scan."""
import jm,sys; from jm import *; from lim import tab
def sS():
    sh=[];cs=[]; f=open(H+'/../data/one-series.txt'); h=f.readline().split(); assert h[0]=='S'; c0=int(h[1])/2**32
    for _ in range(int(h[2])): a,b=f.readline().split(); sh.append(int(a)); cs.append(int(b)/2**32)
    return np.array(sh),np.array(cs),c0,0.
jm.smaj=sS
if __name__=='__main__':
    for f in sys.argv[1:]:
        S=SerC(f); si=int('/e' in f)
        for k in range(len(S.c)):
            z=S.z0+k*S.dz; j=sup(S.c[k],S.q,z,si,100); al=(6.91+tab(z,1)+.6) if si else 11.06+tab(z,0)+3
            print('%s z %.4f: sup %.3f at r %.2f phi %.3f, allowed %.3f, left %.3f | true limit - table %+.3f, loss of the mean %.3f'%('E' if si else 'J',z,j[0],j[1],j[2],al,al-j[0],S.mean[k]-tab(z,si),j[4]-S.mean[k]),flush=True)
