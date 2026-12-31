"""sample.py DIR OUT.npz T.pt : raises of the finished files of a sample (onepass.py export) with the number of the block of each row, and by set the difference to the raises of the state T.pt: Lean's need minus table, one value for each rectangle (mean and largest over the angles)"""
import sys,os; H=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,H)
import numpy as np,torch,onepass as O
D,dst,src=sys.argv[1:]; out=dst+'.tmp.npz'; O.export(D,out); z=dict(np.load(out)); bl=[]
for f in O.plan(D)['files']:
    g=D+'/row/'+f['name']+'.key'
    if os.path.exists(D+'/lib/One%s.olean'%f['name']) and os.path.exists(g):
        B={tuple(c):b for c,b in zip(f['cells'],f.get('block') or [-1]*len(f['cells']))}; bl+=[B[int(c),int(e)] if (int(c),int(e)) in B else B.get((int(c),-1),-1) for c,e in np.fromfile(g,np.uint16).reshape(-1,4)[:,:2]]
bl=bl if len(bl)==len(z['m']) else [-1]*len(z['m']); z['block']=np.array(bl); assert len(bl)==len(z['m']); np.savez_compressed(out,**z); os.replace(out,dst)
d=torch.load(src,weights_only=False,mmap=True); Z,SX,SZ=d['Z'],d['SX'],d['SZ']; R=[]
for (c,e),m,p in zip(z['ij'],z['m'],z['part']): R.append((Z[c,e] if m==1 else SZ[int(SX[c,e])+p]).numpy())
R=np.stack(R)[:,:1024]; x=z['z']-R
print('%-5s %5s | need - table: mean, mean of the largest over angles | worst rectangle: mean, largest'%('set','rows'))
for s in sorted(set(z['set'])): i=z['set']==s; y=x[i]; print('%-5s %5d | %+.3f %+.3f | %+.3f %+.3f   blocks %d'%(s,i.sum(),y.mean(),y.max(1).mean(),y.mean(1).max(),y.max(),len(set(z['block'][i]))))
