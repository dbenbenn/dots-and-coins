"""exp.py c.npz kind eps: writes data/pair-<kind>-<z>.txt (kind J: three corners, E: one corner) for every node: first line '0 0 c0', then 'N m c'; integers, unit 2^-24;
sum over the lines of c J_m(wn N r) cos(m phi); c0 raised by eps (allowance for the cells)"""
import sys; from jm import *
S=SerC(sys.argv[1]); U=2**24
for k in range(len(S.c)):
    sh,A,a0=series(S.c[k],S.q); z=S.z0+k*S.dz; f=open(H+'/../data/pair-%s-%.4f.txt'%(sys.argv[2],z),'w'); f.write('0 0 %d\n'%np.ceil((a0+float(sys.argv[3]))*U))
    for m in range(len(A)): f.write(''.join('%d %d %d\n'%(a,m,round(b*U)) for a,b in zip(sh,A[m])))
    print(f.name,'limit %.4f c0 %.4f'%(S.mean[k],a0+float(sys.argv[3])))
