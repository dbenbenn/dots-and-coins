from fit import *
for ser in ('w48','w40'):
    z=np.load('/tmp/one/%s-orbits.npz'%ser); Q=float(z['Q'])
    for (Na,Nb) in ((512,887),):
        D=np.load('/tmp/one/F_%d_%d.npz'%(Na,Nb)); P=Sp(Na,Nb,Q)
        for nm in 'SB': s=P.syn(z[nm]/float(z['U']))-D[nm]; print(ser,nm,'mean %.4f'%s.mean(),' '.join('%g:%.3f'%(q,(s<q).mean()) for q in (.005,.01,.02,.05,.1,.2,.4,.8,1.6)),'max',s.max())
