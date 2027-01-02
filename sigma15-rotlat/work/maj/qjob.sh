#!/bin/sh
# qjob.sh: W-slice checks of the J candidate merges and the data for the E ridge, then the J merges away from 2 asked by part C (bosgame, 5 threads)
cd "$(dirname "$(readlink -f "$0")")"; F=$HOME/.cache/rotlatM/final; M=$HOME/.cache/rotlatM/out-M
echo "== W slices MJ-1.99998-2.0005"
./pw wcheck.py J $F/MJ-1.99998-2.0005.npz $M/MJ-1.99998-2.0005/MJ-1.99998-2.0005.table 2.000001 1.999999 2.00001 1.99999 2.0001 2.00003 2.0003 2.0005
echo "== W slices MEr-1.99998-2.0005 (z < 2 side and inside)"
./pw wcheck.py E $F/MEr-1.99998-2.0005.npz $HOME/.cache/rotlatM/out-Er/ME-1.99998-2.0005/MEr-1.99998-2.0005.table 1.999999 2.00001 1.99999 2.0001 2.00003 2.0003 2.0005
for s in 1.9998:1.99995 1.9998:1.99998; do a=${s%:*}; b=${s#*:}; nm=MJ-$a-$b; mkdir -p $M/$nm; echo "== $nm"
 ./pw merge.py J $F/J3h2.npz $a $b $F/$nm.npz && ./pw export.py J $F/$nm.npz $M/$nm .05 .04 | tee $M/$nm/$nm.table; ./symck.sh $M/$nm/wd-J-*.txt
 ./pw singular.py J $F/$nm.npz; ./pw verify.py J $F/$nm.npz $F/$nm-v.npz
 ./pw wcheck.py J $F/$nm.npz $M/$nm/$nm.table 1.99985 1.9999 1.99992 1.99995 1.99997 1.99998; done
for nm in MJ-1.99995-2.0005 MJ-1.9999-2.0005; do echo "== W slices $nm"; ./pw wcheck.py J $F/$nm.npz $M/$nm/$nm.table 2.000001 1.999999 2.00001 1.99999 2.0001 2.0003 2.0005 1.99995; done
echo ALLDONE
