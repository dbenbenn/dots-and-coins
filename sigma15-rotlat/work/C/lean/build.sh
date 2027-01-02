#!/bin/sh
set -e; cd /home/claude/claude/prove2me_workspace; W=Solutions
for M in Sigma15/SxPNum Sigma15R/OneBd Sigma15R/OneCore Sigma15R/OneCoreB Sigma15R/OneSumC Sigma15R/PrF Sigma15R/PrI Sigma15R/PrK Sigma15R/PrTp Sigma15R/BesW Sigma15R/PpC Sigma15R/PpT Sigma15R/PrOp Sigma15R/PrQp Sigma15R/PrUp Sigma15R/PrVp; do
  f=/tmp/pro/$(echo $M | tr / _).c; o=${f%.c}.o
  if [ ! -f $o ] || [ $W/$M.lean -nt $o ]; then LEAN_PRIORITY=8 lake env lean -c $f $W/$M.lean; nice lake env leanc -c -O3 -DNDEBUG -o $o $f; fi
done
LEAN_PRIORITY=8 lake env lean --root=/tmp/pro -c /tmp/pro/main.c /tmp/pro/PrOT.lean
nice lake env leanc -c -O3 -DNDEBUG -o /tmp/pro/main.o /tmp/pro/main.c
nice lake env leanc -c -o /tmp/pro/shim.o /tmp/prc/shim.c
lake env leanc -o /tmp/pro/prot /tmp/pro/*.o
