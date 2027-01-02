#!/usr/bin/env bash
# onesum_build.sh NAME.. : compile OneSum modules one after the other (2 threads, 7 GB) with the machine code of the checker (/tmp/onesum/libonesum.so); stops at the first error
set -e; cd /home/claude/claude/prove2me_workspace; L=.lake/build/lib/lean/Solutions/Sigma15R; export LEAN_NUM_THREADS=2 LEAN_PRIORITY=8
for n in "$@"; do s=$(date +%s); echo "$n .."; lake env lean -M 7000 -j 2 --load-dynlib=/tmp/onesum/libonesum.so -o $L/$n.olean -i $L/$n.ilean Solutions/Sigma15R/$n.lean; echo "$n done, $(( $(date +%s) - s )) s"; done
echo ALL DONE
