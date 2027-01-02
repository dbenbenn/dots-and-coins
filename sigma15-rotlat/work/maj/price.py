"""price.py K table... : cost of raising P at the lattice points (psi = 0 mod 60 deg) by the bump of bump.py, per node of the given tables
(fits final/NAME.npz for table NAME.table; the last table wins per node): P + eps at the corner now, and for heights 1..8 the rise
of the mean and the drop of left (= allowed - sup of the scan with the bump)."""
from bump import *
if __name__=='__main__':
    K=sys.argv[1]; f=Fr(n=N,na=NA); B=kernel(f); S=Sup(f,K); F=os.path.expanduser('~/.cache/rotlatM/'); node={}
    for nm in sys.argv[2:]:
        Z=np.load(F+'final/%s.npz'%nm); ep={}
        for l in open(F+'out/%s.table'%nm):
            c=l.split('|')
            if len(c)>7 and c[1].startswith(K+' '): ep[round(float(c[1][2:]),7)]=(float(c[3]),float(c[6]))
        for j,z in enumerate(Z['z']):
            if round(float(z),7) in ep: node[round(float(z),7)]=(nm,Z['a'][j],*ep[round(float(z),7)])
    print('bump: mean per unit height %.3e; values at x = .005 .01 .02, psi = .05: %s'%(B[f.r0,0].real,f.at(B,np.array([[.005,0,0],[.01,0,0],[.02,0,0],[0,0,.05]])).round(3)))
    HS=[1,2,4,6,8]; print('node | fit | P+eps at corner | allowed | left now | drop of left for heights %s | mean per unit'%HS)
    for z in sorted(node):
        nm,a,al,eps=node[z]; p0=float(f.at(a,np.zeros((1,3)))[0]); l0=al-S(a,z)[0]; d=[l0-(al-S(a+np.float32(h)*B,z)[0]) for h in HS]
        print('%.7f | %s | %.2f | %.3f | %.3f | %s | %.2e'%(z,nm,p0+eps,al,l0,' '.join('%.4f'%x for x in d),B[f.r0,0].real),flush=True)
