#!/bin/sh
# ejob3.sh: more z for the W-slice check of the merged E cell [1.99998, 2.0005] with the ridge (MEr3), after qjob
cd "$(dirname "$(readlink -f "$0")")"; F=$HOME/.cache/rotlatM/final; R=$HOME/.cache/rotlatM/out-Er/ME3-1.99998-2.0005
while systemctl --user is-active -q job-rotlat-qjob; do sleep 60; done
./pw wcheck.py E $F/MEr3-1.99998-2.0005.npz $R/MEr3-1.99998-2.0005.table 2.000003 2.00005 2.0002 2.0004 1.999995 2.00015 2.00025 2.00035 2.00045 1.999985; echo ALLDONE
