#!/usr/bin/env bash
# cyc2.sh TABDIR DIR START NAME N [FLOOR -.25] [SECS 240] [MARGIN .15] : N times: training (floor.sh, one round), then Lean's triangle check without proof with its threshold lowered by MARGIN (WhereM.lean, 4 min): the leaves above it, near misses too, are hard triangles of the next round. Stops when nothing is above the true threshold: TABDIR/OK.pt
cd ~/claude/disk42-search/fifteen; B=$1; D=$2; c=$3; H=lean/native/store; M=${8:-.15}; export SRUN=$HOME/claude/disk42-search/fifteen-run/srun NOCHECK=1 TH=${TH:-12}; mkdir -p $D/src
for ((i=0;i<=$5;i++)); do t=$4$i
if [ $i -gt 0 ]; then bash box/tab/${FL:-floor.sh} $B $c $t ${6:--.25} ${LR:-.00003} 1 ${7:-240} | rg -A1 climbing | cut -c1-170; c=${t}1; fi          # round 0: only the check of START
.pyenv/bin/python3 $H/diag.py $B/$c.pt $B/T.pt $D 2>&1 | rg 'Error|chk'
sed "s/MARGIN/$(python3 -c "print(int($M*2**40))")/; s/CAP/${CAPL:-25}/; s#OUT#$D/wm.txt#" $H/WhereM.lean > $D/src/WhereM.lean; rm -f $D/wm.txt; bash $H/run.sh $D WhereM > $D/wm.err 2>&1; tail -1 $D/wm.txt | rg -q MEND || { echo "no result"; head -c 500 $D/wm.err; exit 1; }
.pyenv/bin/python3 - $D $B/leaf_$t.hard.npz $c <<'P'
import sys,numpy as np
D,out,c=sys.argv[1:4]; L=[l.split() for l in open(D+'/wm.txt')]; M=np.array([list(map(int,l[1:])) for l in L if l[0]=='M']).reshape(-1,5); R=np.array([list(map(int,l[1:])) for l in L if l[0]=='L'],float).reshape(-1,7); Th=[tuple(map(int,l[1:])) for l in L if l[0]=='T']; g=np.random.default_rng(1)
b=np.fromfile(D+'/cert.bin',np.int64); X=b[5+b[1]:5+b[1]+b[3]]/2**28; bad=M[M[:,4]>0]; e=R[:,0]/2**40; B=R[:,1:]/2**40; O=[]
print('=== check %s: above the margin %d triples, FAILING %d (largest excess %.3f), thin failing %d'%(c,len(M),len(bad),max(M[:,4].max() if len(M) else 0,0)/2**40,len(Th)))
for m in sorted(bad.tolist(),key=lambda m:-m[4])[:12]: print('  ',m[:3],'%.3f'%(m[4]/2**40),' '.join('%.4f..%.4f'%(X[k],X[k+1]) for k in m[:3]))
for t in Th: print('   thin',t,' '.join('%.4f..%.4f'%(X[k],X[k+1]) for k in t))
for k in range(12):
    if not len(B): break
    u=np.array([k>>2&1,k>>1&1,k&1]) if k<8 else g.random((len(B),3)); x=B[:,[0,2,4]]+(B[:,[1,3,5]]-B[:,[0,2,4]])*u; x=np.sort(x,1)[:,::-1]; x[:,0]=np.minimum(x[:,0],x[:,1]+x[:,2]-1e-9); O.append(x[x[:,0]>=x[:,1]])
for f in Th:
    l,h=X[list(f)],X[[k+1 for k in f]]; u=l+(h-l)*g.random((60000,3)); u[30000:,0]=u[30000:,1]+u[30000:,2]*(1-2*g.random(30000)); u=np.sort(u,1)[:,::-1]; w=(u[:,0]<=u[:,1]+u[:,2])&(u[:,2]>1e-6)&(u[:,0]<=h.max())&(u[:,0]>=l.min()); O.append(u[w][:20000])
if O: np.savez(out,C=np.concatenate(O))
open(D+'/ok','w').write('1' if len(bad)+len(Th)==0 else '0')
P
[ "$(cat $D/ok)" = 1 ] && { cp $B/$c.pt $B/OK.pt; echo "=== NO FAILURE $c"; break; }
done; echo "=== end cyc2"
