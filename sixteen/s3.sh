#!/usr/bin/env bash
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=3; H=$1
(GRID=a TAG=s3a ./py sur3.py $H out/sa.npz >out/s3a.log 2>&1)& (GRID=a DMIN=.03 SEED=2 TAG=s3d ./py sur3.py $H out/sa.npz >out/s3d.log 2>&1)& wait; tail -qn1 out/s3a.log out/s3d.log
