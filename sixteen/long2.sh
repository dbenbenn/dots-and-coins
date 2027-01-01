#!/usr/bin/env bash
# long2.sh HOURS: rotation weights (best window, rules) and the general kernel, side by side
H=$1; export OMP_NUM_THREADS=2 OPENBLAS_NUM_THREADS=1 FS=32768; P="out/r1q16.npz out/m3.npz out/ruled.npz out/rwq16.npz"
(TAG=W16 STEPS=1200 ./py rotlp.py q 16 $H w $P out/rw.npz >out/W16.log 2>&1)&
(TAG=W16d DMIN=.1 STEPS=1200 SEED=2 ./py rotlp.py q 16 $H w $P out/rwd.npz out/rwd2.npz >out/W16d.log 2>&1)&
(TAG=W17d DMIN=.1 STEPS=1200 SEED=3 ./py rotlp.py q 17 $H w >out/W17d.log 2>&1)&
(TAG=R16d LOC=1 NH=8 DMIN=.1 STEPS=1200 SEED=4 FS=16384 ./py rule.py q 16 $H $P out/loc8d.npz out/rule8d.npz >out/R16d.log 2>&1)&
(TAG=R16 NH=3 STEPS=1500 SEED=5 FS=16384 ./py rule.py q 16 $H $P out/ruleq16.npz >out/R16.log 2>&1)&
(TAG=X16 NL=12 STEPS=800 BATCH=48 ROUNDS=25 ./py xq.py 16 $H run_w16s.npz out/xq6.npz out/qd3.npz >out/X16.log 2>&1)&
wait; tail -qn1 out/W16.log out/W16d.log out/W17d.log out/R16d.log out/R16.log out/X16.log
