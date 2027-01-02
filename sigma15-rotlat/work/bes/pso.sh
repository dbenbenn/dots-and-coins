#!/usr/bin/env bash
# pso.sh [N [MODULE ...]]: with a number the library libpairN.so of a further program: the modules below, BesSp and MODULE. Without: one library ~/.cache/rotlatD/libpair.so with all program modules of parts C, P, D (no Mathlib). Only what changed is compiled; the oleans of the workspace must be up to date.
set -e; W=~/claude/prove2me_workspace; O=~/.cache/rotlatD; mkdir -p $O; cd $W; B=.lake/build/lib/lean
M="Sigma15/SxPNum Sigma15R/OneBd Sigma15R/OneCore Sigma15R/OneCoreB Sigma15R/OneSumC Sigma15R/OneSumDat Sigma15R/BesC Sigma15R/BesW Sigma15R/PrF Sigma15R/PrI Sigma15R/PrK Sigma15R/PpC Sigma15R/PpT Sigma15R/PrTp Sigma15R/PrOp Sigma15R/PrQp Sigma15R/PrUp Sigma15R/PrVp Sigma15R/PrWp Sigma15R/PrZp Sigma15R/BesQp"
N=$1; [ -n "$N" ] && M="$M Sigma15R/BesSp$(printf ' Sigma15R/%s' "${@:2}" | sed 's# Sigma15R/$##')"; export N
L=""; one(){ x=$1; n=${x//\//_}; [ $O/$n.o -nt $B/Solutions/$x.olean ] && exit 0
  if [ $x = Sigma15/SxPNum ]; then cp .lake/build/ir/Solutions/$x.c $O/$n.c; else   # built by lake: its initializer carries the package name
  LEAN_PRIORITY=8 LEAN_NUM_THREADS=1 lake env lean -c $O/$n.c Solutions/$x.lean > $O/$n.log 2>&1 || { cat $O/$n.log; exit 1; }; fi
  lake env leanc -c -fPIC -O3 -DNDEBUG -DLEAN_EXPORTING -march=x86-64-v3 -o $O/$n.o $O/$n.c; echo "$x"; }
export -f one; export O B
printf '%s\n' $M | xargs -P 4 -I{} bash -c 'one {}'
for x in $M; do L="$L $O/${x//\//_}.o"; done
S=$O/libpair$N.so; new=; for o in $L; do [ $o -nt $S ] && new=1; done; [ -f $S ] && [ -z "$new" ] || lake env leanc -shared -o $S $L; ls -la $S
