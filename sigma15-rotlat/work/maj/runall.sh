#!/bin/sh
# K z0 z1 out rounds sweeps big(=room above which fewer waves are used)
D=/home/claude/.cache/rotlatM/final; mkdir -p $D
./py polish.py J 1.9976 2.0141 $D/J3.npz 13 8 2.6
./py polish.py E 1.9989 2.0131 $D/E6.npz 8 8 2.6
./py polish.py J 1.4466 1.5294 $D/J2.npz 8 8 2.6
./py polish.py J .3212 .5282 $D/J1.npz 8 8 2.6
./py polish.py E .2799 .3213 $D/E1.npz 8 8 2.6
./py polish.py E .5281 .5401 $D/E2.npz 8 8 2.6
./py polish.py E 1.4399 1.4467 $D/E3.npz 8 8 2.6
./py polish.py E 1.4624 1.4851 $D/E4.npz 8 8 2.6
./py polish.py E 1.5293 1.5351 $D/E5.npz 8 8 2.6
./py polish.py E 1.9939 1.9977 $D/E7.npz 8 8 2.6
./py polish.py E 2.0139 2.0251 $D/E8.npz 8 8 2.6
echo ALLDONE
