#!/bin/sh
# ejob.sh: E ridge at W (coordinator's task 1): check of the merged cell [1.99998, 2.0005] with the ridge, and the variants from 1.9999 and 1.9998
cd "$(dirname "$(readlink -f "$0")")"; F=$HOME/.cache/rotlatM/final; R=$HOME/.cache/rotlatM/out-Er; M=$HOME/.cache/rotlatM/out-M
for z in 1.9999 1.9998; do
 echo "== variant $z"; mkdir -p $M/ME-$z-2.0005 $R/ME-$z-2.0005
 ./pw merge.py E $F/E6f.npz $z 2.0005 $F/ME-$z-2.0005.npz && ./pw export.py E $F/ME-$z-2.0005.npz $M/ME-$z-2.0005 .05 .04 > $M/ME-$z-2.0005/ME-$z-2.0005.table
 SP=.53 ./pw deficit.py E $F/E6f.npz $M/ME-$z-2.0005/ME-$z-2.0005.table $z 2.0005 && ./pw ridge.py E $F/E6f.npz deficit-E.npz 2.0 $F/E6r-$z.npz $z
 ./pw merge.py E $F/E6r-$z.npz $z 2.0005 $F/MEr-$z-2.0005.npz && ./pw export.py E $F/MEr-$z-2.0005.npz $R/ME-$z-2.0005 .05 .04 | tee $R/ME-$z-2.0005/MEr-$z-2.0005.table
 ./pw deficit.py E $F/E6r-$z.npz $R/ME-$z-2.0005/MEr-$z-2.0005.table $z 2.0005 && ./pw -c "
import numpy as np; D=np.load('deficit-E.npz'); k=sorted(x for x in D.files if x.startswith('d')); z0=float(k[0][1:]); t=(2-z0)/(2.0005-z0); d=(1-t)*D[k[0]]+t*D[k[1]]; print('variant $z: combined L + .5 - (P + eps) at z = 2: max %.3f'%d.max())"
done
echo "== checks of MEr-1.99998-2.0005"
T1=$R/ME-1.99998-2.0005/MEr-1.99998-2.0005.table
./pw wcheck.py E $F/MEr-1.99998-2.0005.npz $T1 2.0 2.000001 2.00001 2.00003 2.0001 2.0002 2.0003 2.0004 2.0005 1.999999 1.99999 1.99998
./pw singular.py E $F/MEr-1.99998-2.0005.npz; ./pw verify.py E $F/MEr-1.99998-2.0005.npz $F/MEr-1.99998-2.0005-v.npz; ./symck.sh $R/ME-1.99998-2.0005/wd-E-*.txt; echo ALLDONE
