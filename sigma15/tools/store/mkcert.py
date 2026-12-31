"""mkcert.py CERT.pt SIDE.npz DIR [side] : certificate of box/train2.py and the runs of S (native/one/runs.py) -> DIR/cert.bin, DIR/runs.bin, DIR/src/{StoreCert,StoreRuns}.lean, for the store in DIR.
With `side` the runs are taken from the model S of SIDE.npz plus the loss of RESUME.md instead of the sample (for tests)."""
import sys,json,os,numpy as np,torch
H=os.path.dirname(os.path.abspath(__file__)); sys.path[:0]=[H+'/../one']; ce,si,D=sys.argv[1:4]; K=17320.508075688772
d=torch.load(ce,weights_only=False,map_location='cpu'); L=d['L'].double().numpy(); nd=d['nodes'].numpy(); NM,_,R=L.shape; Y=np.array(json.load(open(D+'/meta.json'))['Y'],np.int64)
N=8*np.round(nd[1:]*2**25).astype(np.int64); X=np.r_[0,np.unique(np.r_[N,Y])]; assert (np.diff(X)>2).all() and N[0]==X[1]; Li=np.round(L*65536).astype(np.int64)
z=np.load(si); C1=-692.187; print('constant of the side file',float(z['c']),'Lean needs 6/13 of',C1)          # Facts.const: C0 = -692.187 (Ex/K0.lean), unit of Phi in Lean
import runs as Q
RR=Q.all_runs()
if 'side' in sys.argv[4:]:
    g,s=z['g'],z['s']; o=np.maximum(0,1.6*(np.maximum(g,1e-4)/.001)**-.61-.5)+.4*np.clip((g-28)/20,0,1)
    for c_ in (2,12**.5,4): o=o+np.where(g>=c_-.002,.4*np.clip((c_+.12-g)/.11,0,1),0)
    RR=[(a,b,np.interp((b+2*a*np.arange(len(v)))/2**25,g,6.5*s+o),k,0) for a,b,v,k,_ in RR]
import mks; mks.write_runs(D,RR,base='side' not in sys.argv[4:])
body=np.concatenate([N,X,Li[0,0],Li[:,2:].ravel()]); h=[NM,len(N),R,len(X),int(np.ceil(C1*2**32))]
np.concatenate([h,body]).astype(np.int64).tofile(D+'/cert.bin'); n=os.path.getsize(D+'/cert.bin')
open(D+'/src/StoreCert.lean','w').write(f'''import Store
import StoreRuns1
import Solutions.Sigma15.StoI
set_option maxHeartbeats 0
namespace SigmaFifteen.Sto.Data
def certN : Array Nat := nat_files% "{D}/cert.bin" 0 {n} 1
@[noinline] def cert : Tri.K.Inp := certOf (bytesA 64 certN[0]! {n} (ByteArray.emptyWithCapacity {n})) raw.Y raw.oT runs1
end SigmaFifteen.Sto.Data
''')
print(f'modes {NM}, nodes {len(N)}, columns {R}, merged nodes {len(X)}, {len(RR)} runs, {sum(len(x[2])-1 for x in RR)} cells of S, of them guessed {sum(x[4] for x in RR)}')
