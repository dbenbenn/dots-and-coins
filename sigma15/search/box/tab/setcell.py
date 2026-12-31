"""setcell.py T.pt BASE.pt D i,j [i,j ...] : IN PLACE in T.pt: raises of the cells (one part each) := those of BASE + D. For cells whose measured raise is an outlier and will be refined: an ASSUMPTION, listed in RESUME.md"""
import sys,torch
from torch.serialization import set_default_mmap_options
import mmap; set_default_mmap_options(mmap.MAP_SHARED); T=torch.load(sys.argv[1],mmap=True,weights_only=False); set_default_mmap_options(mmap.MAP_PRIVATE); B=torch.load(sys.argv[2],mmap=True,weights_only=False)
for c in sys.argv[4:]:
    i,j=map(int,c.split(',')); assert int(T['SM'][i,j])<=1 and int(B['SM'][i,j])<=1; o=T['Z'][i,j].clone(); T['Z'][i,j]=B['Z'][i,j]+float(sys.argv[3]); print(c,'mean',float(o.mean()),'->',float(T['Z'][i,j].mean()))
    if i!=j and torch.equal(o,T['Z'][j,i]): T['Z'][j,i]=T['Z'][i,j]; print('mirror cell too')
