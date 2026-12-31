#!/usr/bin/env bash
# cyc.sh TABDIR DIR START NAME N [FLOOR -.25] [SECS 240] : N times: training (floor.sh, one round), Lean's triangle check without proof (diag.py), its failing leaves (where.sh) as hard triangles of the next round. Stops at 0 failures: certificate TABDIR/OK.pt
cd ~/claude/disk42-search/fifteen; B=$1; D=$2; c=$3; H=lean/native/store; export SRUN=$HOME/claude/disk42-search/fifteen-run/srun
for ((i=1;i<=$5;i++)); do t=$4$i
bash box/tab/floor.sh $B $c $t ${6:--.25} ${LR:-.00003} 1 ${7:-240} | rg -A1 climbing | cut -c1-170; c=${t}1
echo "=== check $c $(date +%H:%M)"; .pyenv/bin/python3 $H/diag.py $B/$c.pt $B/T.pt $D 2>&1 | rg 'triples:|failing|Error'
rg -q '^FAIL' $D/diag.txt || { rg -q 'triples|^i ' $D/diag.txt && { cp $B/$c.pt $B/OK.pt; echo "=== NO FAILURE $c"; break; }; }
bash $H/where.sh $D $B/leaf_$t.hard.npz; .pyenv/bin/python3 - $D <<'P'
import sys,numpy as np; z=np.load(sys.argv[1]+'/fail.npz')
for f,l,h in zip(z['ijk'],z['lo'],z['hi']):
    if f[2]<10: print('thin',f,np.c_[l,h].round(4).tolist())
P
done; echo "=== end cyc"
