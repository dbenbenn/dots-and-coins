#!/usr/bin/env bash
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=4; H=$1
(GRID=m TAG=t3m DMIN=.03 ./py sur3.py $H out/st_m.npz >out/t3m.log 2>&1)& (NOGRID=0 GRID=m SEED=5 TAG=t3n ./py sur3.py $H out/st_m.npz >out/t3n.log 2>&1)& wait; tail -qn1 out/t3m.log out/t3n.log
