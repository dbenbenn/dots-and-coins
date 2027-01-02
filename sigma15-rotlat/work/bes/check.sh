#!/usr/bin/env bash
# check.sh RUN K:lo:hi [threads] : probe on every 8th row and the hard roots of part C for the z cells of a stretch (nothing proved; before the run)
set -e; export LEAN_PRIORITY=8; R=$(realpath $1); J=${3:-4}
python3 $R/pbulk.py probe $R -j $J --only $2; python3 $R/pbulk.py hard $R -j $J --only $2
