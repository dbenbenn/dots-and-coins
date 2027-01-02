#!/bin/sh
# ejob2.sh: checks of the merged E cell [1.9998, 2.0005] with the ridge at 1.9998 (W slices on both sides of z = 2, singular scan, dense verification, symmetry)
cd "$(dirname "$(readlink -f "$0")")"; F=$HOME/.cache/rotlatM/final; R=$HOME/.cache/rotlatM/out-Er/ME-1.9998-2.0005
./symck.sh $R/wd-E-*.txt
./pw wcheck.py E $F/MEr-1.9998-2.0005.npz $R/MEr-1.9998-2.0005.table 2.0 2.000001 2.00001 2.0001 2.0003 2.0005 1.999999 1.99999 1.9999 1.99985 1.9998
./pw singular.py E $F/MEr-1.9998-2.0005.npz; ./pw verify.py E $F/MEr-1.9998-2.0005.npz $F/MEr-1.9998-2.0005-v.npz; echo ALLDONE
