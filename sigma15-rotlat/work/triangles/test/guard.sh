#!/usr/bin/env bash
# guard.sh MODULE : runs lean on src/MODULE.lean and stops it when it uses more than 7.8 GB
T=/tmp/tri-a; cd ~/claude/prove2me_workspace; P=$(lake env printenv LEAN_PATH); export LEAN_PRIORITY=8
LEAN_PATH=$P:$T/lib lean -j2 --root=$T/src --load-dynlib=$T/libsto.so --load-dynlib=$T/so/far.so $T/src/$1.lean > $T/$1.out 2>&1 & p=$!; m=0
while kill -0 $p 2>/dev/null; do r=$(ps -o rss= -p $p $(ps -o pid= --ppid $p) | awk '{if($1>m)m=$1}END{print m+0}'); [ $r -gt $m ] && m=$r; if [ $r -gt 7800000 ]; then for q in $(ps -o pid= --ppid $p) $p; do kill $q; done; echo "stopped at $r kB"; fi; sleep .5; done
echo "peak $((m/1000)) MB"; cat $T/$1.out
