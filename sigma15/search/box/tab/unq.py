"""unq.py IN.pt OUT.pt : undoes the packing of raises in 1/128 (offset 4, rounded up) made for the copy to beelink"""
import sys,torch,shutil
d=torch.load(sys.argv[1],weights_only=False)
for k in ('Z','SZ'): d[k]=d[k].float()/128-4
torch.save(d,sys.argv[2])
