#!/usr/bin/env bash
# onesum_all.sh ORBITS.npz [SERIES.txt]: everything of OneSum from new orbit coefficients: data, theory, machine code, runs, final theorems. About half a thread hour: start through section.py run.
# needs the compiled modules OneBd, OneCore, OneCoreB, OneIf, PrB, BesJ and the objects /tmp/oneb/One{Bd,Core,CoreB}.o of the current sources (one/lean_c.sh NAME x)
set -e; H=/home/claude/claude/disk42-search/fifteen/rotlat/one; O=/tmp/onesum; mkdir -p $O; export LEANX="-M 7000 -j 2" LEAN_NUM_THREADS=2
/tmp/py3 $H/onesum_gen.py "$1" "${2:-$H/../data/one-series.txt}"; /tmp/py3 $H/onesum_runs.py
for x in OneSumC OneSumDat; do $H/lean_c.sh $x x; done
(cd /home/claude/claude/prove2me_workspace; for o in OneBd OneCore OneCoreB; do [ /tmp/oneb/$o.o -nt Solutions/Sigma15R/$o.lean ] || { echo "stale $o.o"; exit 1; }; done; gcc -shared -o $O/libonesum.so /tmp/oneb/One{Bd,Core,CoreB,SumC,SumDat}.o)
for x in OneSumM OneSumI OneSumP; do $H/lean_c.sh $x; done
bash $H/onesum_build.sh OneSumR{0,1,2,3,4,5,6,7,8} OneSum
$H/lean_c.sh OneFin
