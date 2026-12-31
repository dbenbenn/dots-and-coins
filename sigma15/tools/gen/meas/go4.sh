#!/usr/bin/env bash
# go4.sh N TAG=CLASSES ... : sample, run, compare, one group after the other
cd ~/claude/disk42-search/fifteen; G=/tmp/sigma15-native/gen; N=$1; shift; Q=$#; k=0
for a in "$@"; do T=${a%%=*}; .pyenv/bin/python3 $G/go4.py $T ${a#*=} $N && TO=20000 $G/run2.sh Si1 $T 2>&1 | grep -v lean-cap; V=1 .pyenv/bin/python3 $G/ev4.py $T > $G/$T.txt; k=$((k+1)); echo "$k/$Q $a"; tail -n +1 $G/$T.txt | sed -n '/^class/,$p'; done
