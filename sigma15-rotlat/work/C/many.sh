#!/bin/bash
# many.sh LIST SNAPDIR: hard-root samples (1000 uniform + 1000 singular) on z cells "K z0 z1 single" with the wave files in SNAPDIR
D=/home/claude/.cache/rotlatC/hr; S=$2
while read K z0 z1 sg; do
  o=$S/$K-$z0-$z1.out
  [ -f $o ] && grep -q TOTAL $o && continue
  bash $D/hr.sh $K $z0 $z1 $sg 3 $o $S
  echo "$K $z0 $z1 $(grep TOTAL $o)" >> $S/summary.txt
done < $1
