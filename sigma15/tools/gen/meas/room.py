"""room.py SAMPLE TAG STATEFILE : corner table minus Lean's bound minus the payment 2*L*s1 of the strips, for L = 3000 3500 4500; the raise of the corner that is missing: mean over the angle of the positive part, and its largest value"""
import sys; sys.path[:0]=['/tmp/sigma15-native/gen']; from cmpb import *
d=torch.load(sys.argv[3],weights_only=False,mmap=True); lin=lambda v:(v[...,1:]+v[...,:-1])/2; S=pickle.load(open(G_+sys.argv[1]+'.pkl','rb')); T0=lin(d['TT'][0,0].numpy().astype(float)); ZE=d['SZ'][int(d['SX'][0,0])].numpy().astype(float) if int(d['SM'][0,0])>1 else d['Z'][0,0].numpy().astype(float)
print({k:getattr(v,'shape',v) if not isinstance(v,dict) else list(v) for k,v in d.items()}); print('corner mean',(T0+ZE).mean())
for z,h,t in read(sys.argv[2]):
    s=S[int(z[0])]
    if t is None: continue
    n=2**int(z[4]); u=60000.*int(z[7])/2**60/(n*int(z[6])**2); t=t.reshape(2,2,n)*u; c=np.array([float(h[8])*u,float(h[9])*u]); LL=np.minimum(lin(up2(t,n)),c[:,None,None]).max((0,1))
    print('%.3g %.3g Lean %.2f'%(s['X'][0],s['Y'][0],LL.mean()),*['| L %d missing mean %.2f max %.2f net %.2f'%(L,np.maximum(e,0).mean(),e.max(),e.mean()) for L in (3000,3500,4500) for e in [LL+2*L*s['X'][0]-T0-ZE]])
