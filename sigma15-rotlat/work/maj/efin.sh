#!/bin/sh
# efin.sh: checks of out-Efinal's new cells 1.999 .. 2.0005 (Ei, ME3): singular scan, dense verification, W slices near 2, check of the integer files; after finj3
cd "$(dirname "$(readlink -f "$0")")"; F=$HOME/.cache/rotlatM/final
while systemctl --user is-active -q job-rotlat-finj3; do sleep 60; done
./pw singular.py E $F/Efinal.npz; ./pw verify.py E $F/Efinal.npz $F/Efinal-v.npz; echo FINISHED Efinal
./pw check.py E $HOME/.cache/rotlatM/out-Efinal 20000; echo ALLDONE
