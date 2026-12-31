"""freeze.py T.pt [check] : checksums of the parts of T that the bulk run of the pairs depends on (nodal values TT, nodes NS, parts SM and SX, rule q); with 'check' compared with FREEZE.json"""
import sys,json,hashlib; import numpy as np,torch
T=torch.load(sys.argv[1],weights_only=False,mmap=True); h={k:hashlib.sha256(np.ascontiguousarray(np.asarray(T[k])).tobytes()).hexdigest() for k in ('TT','NS','SM','SX','q','ZE')}; f='box/tab/FREEZE.json'
if len(sys.argv)>2: o=json.load(open(f)); print({k:h[k]==o[k] for k in o}); sys.exit(any(h[k]!=o[k] for k in o))
json.dump(h,open(f,'w'),indent=1); print(h)
