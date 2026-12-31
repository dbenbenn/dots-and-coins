"""corner.py T.pt OUT.pt [BASE PEAK FROM] : T with the raises of the first cell (0,0), all its parts, higher by BASE at every angle step and by PEAK from angle step FROM on (Lean's need at the smallest triangles, measured by sigma15-native 28 Dec: .1, 2, 1005). A file of 1024 values may replace BASE."""
import sys,os,shutil,numpy as np,torch
a=sys.argv; d=torch.load(a[1],weights_only=False); b=a[3] if len(a)>3 else '.1'
if os.path.exists(b): x=torch.tensor(np.loadtxt(b),dtype=torch.float32)
else: x=torch.full((1024,),float(b)); x[int(a[5]) if len(a)>5 else 1005:]=float(a[4]) if len(a)>4 else 2.
assert x.shape==(1024,); d['Z']=d['Z'].float(); print('shapes',tuple(d['Z'].shape),tuple(d['SZ'].shape),'parts of (0,0)',int(d['SM'][0,0]),'first index',int(d['SX'][0,0]),'NS',np.asarray(d['NS'])[:4])
d['Z'][0,0]+=x; d['SZ']=d['SZ'].float(); s,m=int(d['SX'][0,0]),int(d['SM'][0,0])
if s>=0: d['SZ'][s:s+m*m]+=x
torch.save(d,a[2]); z=a[1]+'.side.npz'; shutil.copy(z if os.path.exists(z) else a[1].replace('KEEP-T','T')+'.side.npz',a[2]+'.side.npz'); print('raised by mean',float(x.mean()),'max',float(x.max()))
