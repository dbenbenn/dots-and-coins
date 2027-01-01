#!/usr/bin/env bash
H=$1; export OMP_NUM_THREADS=2 OPENBLAS_NUM_THREADS=1 FS=32768; P="out/r1q16.npz out/m3.npz out/ruled.npz out/rwq16.npz"
(TAG=W16 STEPS=1200 ./py rotlp.py q 16 $H w $P out/rw.npz >out/W16.log 2>&1)&
(TAG=W16d DMIN=.1 STEPS=1200 SEED=2 ./py rotlp.py q 16 $H w $P out/rwd.npz >out/W16d.log 2>&1)&
wait; tail -qn1 out/W16.log out/W16d.log
