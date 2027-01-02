#!/bin/sh
# finj3.sh: the final J3 set (J3h2, B5 ridge at 1.9995 1.9998 2.0005 2.001, node 2 dropped) -> out-J3final, with checks and the SHA-256 list
cd "$(dirname "$(readlink -f "$0")")"; F=$HOME/.cache/rotlatM/final; O=$HOME/.cache/rotlatM/out-J3final; mkdir -p $O
./pw final3.py $F/J3h2.npz $F/J3final.npz .5 .405 1.9995 1.9998 2.0005 2.001
./pw export.py J $F/J3final.npz $O .05 .04 | tee $O/J3final.table
./symck.sh $O/wd-J-*.txt
for x in $O/wd-J-*.txt $O/pair-J-*.txt; do b=$(basename $x); if cmp -s $x $HOME/.cache/rotlatM/out-J3h/$b; then echo "same as out-J3h: $b"; elif cmp -s $x $HOME/.cache/rotlatM/out-M/MJ-1.99998-2.0005/$b; then echo "same as MJ-1.99998-2.0005: $b"; elif cmp -s $x $HOME/.cache/rotlatM/out-J3r/B5/$b; then echo "same as B5: $b"; else echo "NEW: $b"; fi; done
(cd $O && sha256sum wd-J-*.txt pair-J-*.txt > SHA256SUMS)
./pw wcheck.py J $F/J3final.npz $O/J3final.table 1.99999 1.999999 2.0 2.000001 2.00001 2.00003 2.0001 2.0003 2.0005
./pw singular.py J $F/J3final.npz; ./pw verify.py J $F/J3final.npz $F/J3final-v.npz; echo FINISHED J3final
./pw check.py J $O 20000; echo ALLDONE
