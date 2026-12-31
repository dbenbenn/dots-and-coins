"""cor.py SAMPLE TAG [G=g4] : Lean's bound plus the offsets of two strips (.16) minus the table of the corner (T at the first node with the raise of the first part of the first cell), per pair"""
import sys; sys.path[:0]=['/tmp/sigma15-native/gen']; from cmpb import *
d=torch.load('box/tab/%s/T.pt'%(sys.argv[3] if len(sys.argv)>3 else 'g4'),weights_only=False,mmap=True); lin=lambda v:(v[...,1:]+v[...,:-1])/2; S=pickle.load(open(G_+sys.argv[1]+'.pkl','rb')); T0=lin(d['TT'][0,0].numpy().astype(float)); ZE=d['SZ'][int(d['SX'][0,0])].numpy().astype(float) if int(d['SM'][0,0])>1 else d['Z'][0,0].numpy().astype(float)
print('corner table mean %.2f (raise %.2f)'%((T0+ZE).mean(),ZE.mean()))
for z,h,t in read(sys.argv[2]):
    s=S[int(z[0])]
    if t is None: print(z[0],'refused'); continue
    n=2**int(z[4]); u=60000.*int(z[7])/2**60/(n*int(z[6])**2); t=t.reshape(2,2,n)*u; c=np.array([float(h[8])*u,float(h[9])*u]); LL=np.minimum(lin(up2(t,n)),c[:,None,None]).max((0,1)); e=LL+.16-(T0+ZE)
    print(z[0],'k',z[13],'dm',z[14],'tol',z[15],'cells %.2e-%.2e x %.2e-%.2e'%(*s['X'],*s['Y']),'Lean %.2f'%LL.mean(),'above T: mean %.2f max %.2f share %.2f | mean difference %.2f | s %s'%(np.maximum(e,0).mean(),e.max(),(e>.005).mean(),e.mean(),' '.join('%.0f'%(int(x)/1e6) for x in h[3:6])))
