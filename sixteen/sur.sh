#!/usr/bin/env bash
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=2; PL="out/F16.npz out/pstress.npz out/m3.npz out/r1q16.npz out/ruled.npz out/q12.npz out/qd3.npz out/R16d.npz ../fifteen/run_w16s.npz"; H=$1
(GRID=a TAG=sa ./py sur2.py $H $PL >out/sa.log 2>&1)& (GRID=m TAG=sm ./py sur2.py $H $PL >out/sm.log 2>&1)& wait; tail -qn1 out/sa.log out/sm.log
