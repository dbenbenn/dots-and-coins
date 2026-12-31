#!/usr/bin/env bash
# srefr.sh THREADS : for beelink (~/jobs/sigma15-sref, with sref.cpp and todo.txt from "sref.sh 0 todo.txt"): the points of todo.txt, one process per thread, 5 points a time; done chunks are skipped; results out/*.txt (r, value), to be appended to box/tab/sref.txt
cd ~/jobs/sigma15-sref; mkdir -p out; [ -x sref ] || g++ -O3 -march=native -fopenmp -o sref sref.cpp
awk '{for(i=3;i<=NF;i+=5){s=$1" "$2;for(j=i;j<i+5&&j<=NF;j++)s=s" "$j;print s}}' todo.txt > chunks.txt; export OMP_NUM_THREADS=1
one(){ f=out/$(echo "$3" | tr . _).txt; [ -s $f ] && return; n=$1; l=$2; shift 2; paste -d' ' <(printf '%s\n' "$@") <(nice -n 15 ./sref $n $l "$@" | awk '{print $NF}') > $f.t && mv $f.t $f; echo "$(cat out/*.txt | wc -l) points"; }
export -f one; wc -l chunks.txt; xargs -P $1 -L 1 bash -c 'one "$@"' _ < chunks.txt; echo end
