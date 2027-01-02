"""deficit.py K fit.npz table z... : at W (z = 2, psi = 0) the sup over directions of the limit of H (slice 'w' psi = 0 of node 2, n x n grid, 4 offsets)
against P + eps of the given nodes at psi = 0 (eps from the table); prints the largest L + SP - (P + eps) and where (SP: env, default .5), saves deficit-K.npz"""
from polish import *
if __name__=='__main__':
    K,fn,tb=sys.argv[1:4]; zs=[float(x) for x in sys.argv[4:]]; SP=float(os.environ.get('SP','.5')); Z=np.load(fn); f=Fr(n=N,na=NA); fx=f.slices(XS['w'][0]); L=np.asarray(getx(f,K,2.0,'w'))[:,0]
    ep={round(float(l.split('|')[1].split()[1]),7):float(l.split('|')[6]) for l in open(tb) if l.startswith('|') and 'node' not in l}
    X=np.stack([fx.pts(2.0,np.array(OF[o])+[.013,.029]).reshape(len(fx.ps),f.n,f.n,4)[0,...,:2] for o in XS['w'][1]]); out={}
    for z in zs:
        j=int(abs(Z['z']-z).argmin()); e=ep[round(z,7)]; P=np.stack([fx.ev(Z['a'][j],np.array(OF[o])+[.013,.029])[0] for o in XS['w'][1]]); d=L+SP-(P+e); i=np.unravel_index(d.argmax(),d.shape)
        print('z %.7f: eps %.3f; L + %.2f - (P + eps): max %.3f at x %s (L %.2f, P %.2f); share > 0: %.4f, > -.3: %.4f'%(z,e,SP,d.max(),np.round(X[i],4),L[i],P[i],(d>0).mean(),(d>-.3).mean()),flush=True)
        out['d%.7f'%z]=d
    np.savez('deficit-%s.npz'%K,L=L,X=X,**out)
