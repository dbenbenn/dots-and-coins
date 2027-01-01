#!/usr/bin/env bash
# s3b.sh SECONDS: adversarial triangle inequality, lazy LP
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=3; H=$1
(GRID=a TAG=t3a ./py sur3.py $H out/st_a.npz >out/t3a.log 2>&1)& (GRID=a DMIN=.03 SEED=2 TAG=t3d ./py sur3.py $H out/st_d.npz >out/t3d.log 2>&1)& wait; tail -qn1 out/t3a.log out/t3d.log
