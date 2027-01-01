#!/usr/bin/env bash
# longF.sh HOURS: confirmation runs of the cubic for 16, 17, 18
export STEPS=2500 HS=65536 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1; for n in 16 17 18; do (TAG=G$n SEED=1$n ./py run.py c $n $1 out/F$n.npz out/pstress.npz >out/G$n.log 2>&1)& done; wait; tail -qn1 out/G1?.log
