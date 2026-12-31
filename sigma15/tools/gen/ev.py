"""ev.py TAG : short table"""
import sys,contextlib,io; sys.path[:0]=['/tmp/sigma15-native/gen']; from cmpb import *
def ev(tag,name=os.environ.get('SM','s1')):
    S=pickle.load(open(G_+name+'.pkl','rb')); R=[]
    for z,h,t in read(tag):
        k=int(z[0]); s=S[k]; key=(k,z[1].split('/B')[-1][:-4],int(z[5]),z[12]+'v'+':'.join(z[13:]))
        if t is None: R.append((key,' '.join(h[1:]))); continue
        n=2**int(z[4]); u=60000.*int(z[7])/2**60/(n*int(z[6])**2); t=t.reshape(2,2,n)*u; c=np.array([float(h[8])*u,float(h[9])*u]); L=up2(t,n); U=s['U']; V=s['V']; cu=min(s['cap']); lin=lambda v:(v[...,1:]+v[...,:-1])/2
        LL=np.minimum(lin(L),c[:,None,None]); EE=np.minimum(lin(U)+V[:,None,:],cu); TT=lin(s['tb'])+s['R']; d=(LL-TT).max((0,1)); T=[int(x)/1e6 for x in h[3:7]]
        R.append((key,f"tab {EE.mean():6.2f} | L-tab mean {(LL-EE).mean():6.3f} max {(LL-EE).max():5.2f} | room {(TT-EE).mean():.2f} | L>T share {(d>.005).mean():.2f} mean {np.maximum(0,d).mean():.3f} max {d.max():.2f} | s: X {T[0]:.1f} Y {T[1]:.1f} bd {T[2]:.1f} pr {T[3]:.3f} {'' if h[2]=='true' else 'RANGE'} dl {' '.join(h[10:])[:0]}"))
    o=None
    for k,v in sorted(R):
        s=S[k[0]]
        if k[0]!=o: print(k[0],s['c'],s['l'],s['st'],'r %.4f s %.4f'%(s['X'][0],s['Y'][0])); o=k[0]
        print('    ',k[1],'K%d'%k[2],k[3].ljust(14),v)
ev(sys.argv[1])
