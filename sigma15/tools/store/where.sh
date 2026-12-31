#!/usr/bin/env bash
# where.sh DIR OUT.hard.npz : after diag.py with failing triples: follows Lean's subdivision to the leaves that fail (DIR/where.txt: L excess box, W summary per triple) and writes corners and points of these boxes as hard triangles
cd ~/claude/disk42-search/fifteen; D=$1; H=lean/native/store
.pyenv/bin/python3 - $D $H/Where.lean <<'P'
import sys,numpy as np
F=[f for f in np.load(sys.argv[1]+'/fail.npz')['ijk'].tolist() if f[2]>=10]; open(sys.argv[1]+'/src/Where.lean','w').write(open(sys.argv[2]).read().replace('LIST','['+', '.join('(%d, %d, %d)'%tuple(f) for f in F)+']'))
P
bash $H/run.sh $D Where > $D/where.txt 2>&1
.pyenv/bin/python3 - $D $2 <<'P'
import sys,numpy as np
R=np.array([list(map(int,l.split()[1:])) for l in open(sys.argv[1]+'/where.txt') if l.startswith('L ')],float); B=R[:,1:]/2**40; g=np.random.default_rng(1); O=[]; print('leaves',len(R),'largest excess %.3f'%(R[:,0].max()/2**40),'mean %.3f'%(R[:,0].mean()/2**40))
for k in range(12):
    u=(np.array([k>>2&1,k>>1&1,k&1]) if k<8 else g.random((len(B),3))); x=B[:,[0,2,4]]+(B[:,[1,3,5]]-B[:,[0,2,4]])*u; x=np.sort(x,1)[:,::-1]; x[:,0]=np.minimum(x[:,0],x[:,1]+x[:,2]-1e-9); x=np.maximum(x,x[:,:1]*0+1e-5); w=x[:,0]>=x[:,1]; O.append(x[w])
z=np.load(sys.argv[1]+'/fail.npz')          # thin ones (smallest cell below 10): random points of the whole box, more of them near flat
for F,l,h in zip(z['ijk'],z['lo'],z['hi']):
    if F[2]<10:
        u=l+(h-l)*g.random((60000,3)); u[30000:,0]=u[30000:,1]+u[30000:,2]*(1-2*g.random(30000)); u=np.sort(u,1)[:,::-1]; w=(u[:,0]<=u[:,1]+u[:,2])&(u[:,2]>1e-6)&(u[:,0]<=max(h))&(u[:,0]>=min(l)); O.append(u[w][:20000])
O=np.concatenate(O); np.savez(sys.argv[2],C=O); print(len(O),'triangles')
P
