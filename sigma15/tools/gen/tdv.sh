#!/usr/bin/env bash
# tdv.sh "N rc rho tol k dm" ... : sum of mean dl, rs over the strings of every 9th direction bin (F= bins file), 5 at a time
cd /tmp/sigma15-native/gen; i=0
for c in "$@"; do i=$((i+1)); n=v$$_$i; echo "${F:-/tmp/sigma15-native/gen/B128_12_1_1f64n.txt} $c" > $n
 ( s=$(date +%s); HD=2000 ./td.sh $n > $n.o; echo "$c | $(python3 wt.py ${F:-B128_12_1_1f64n.txt} $n.o) | $(awk '/^l/{s+=$8;r+=$10;if($8>m)m=$8}END{printf "%d strings, dl %.2f max %.2f rs %.2f",NR,s,m,r}' $n.o) $(($(date +%s)-s)) s $(rg -v '^l' $n.o|head -1|cut -c1-90)"; rm -f $n $n.o Tn_$n.lean ) &
 [ $((i%5)) = 0 ] && wait; done; wait
