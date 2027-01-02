#!/bin/sh
# final.sh K NAME...: export final/NAME.npz to ~/.cache/rotlatM/out (table NAME.table), symmetry by C/symwd.py, singular scan, a fresh dense verification (verify.py), check of the integer files
cd "$(dirname "$(readlink -f "$0")")"; O=${O:-$HOME/.cache/rotlatM/out}; F=$HOME/.cache/rotlatM/final; K=$1; shift; mkdir -p $O
for x in "$@"; do echo "== $x"; ./pw export.py $K $F/$x.npz $O .05 .04 | tee $O/$x.table
 ./symck.sh $(for z in $(./pw -c "import numpy as np;print(*np.load(\"$F/$x.npz\")[\"z\"])"); do LC_ALL=C printf "$O/wd-$K-%.7f.txt " $z; done)
 ./pw singular.py $K $F/$x.npz; ./pw verify.py $K $F/$x.npz $F/$x-v.npz; echo "FINISHED $x"; done
./pw check.py $K $O 20000; echo ALLDONE
