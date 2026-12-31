#!/usr/bin/env bash
# one.sh FILE.t LIB JOBFILE... : one process per job file
D=/tmp/sigma15-native/gen/proto; F=$1; L=$2; shift 2; cd ~/claude/prove2me_workspace; P=$(lake env printenv LEAN_PATH); i=0
for J in "$@"; do i=$((i+1)); G=$D/${F%.t}_$i$$.lean; cp $D/$F $G; (JOBS=$D/$J LEAN_PRIORITY=8 LEAN_PATH=$P:$D timeout ${TO:-110} lean --load-dynlib=$D/lib$L.so $G 2>&1 | head -${HD:-8}; rm -f $G)& done; wait
