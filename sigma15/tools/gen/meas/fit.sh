#!/usr/bin/env bash
G=/tmp/sigma15-native/gen; Y=~/claude/disk42-search/fifteen/.pyenv/bin/python3; cd ~/claude/disk42-search/fifteen
B="DE2 CA2 DC2 CC2 CB2 BB4 AA3 DD2 BB1 BB3 BA3 A03 AA2 DE3 DC4 CC3 BB4x DD4"; A="BB4 BA3 BB3"
for s in $B; do $Y $G/sets.py $G/zv $s; done 2>&1 | rg -i "error|missing"
for s in $A; do $Y $G/sets.py $G/zw $s; done 2>&1 | rg -i "error|missing"
( for s in $B; do echo "zv plan $G/../../../home/x $s"; done >/dev/null
  for s in $B; do echo "zv $G/plan $HOME/claude/disk42-search/fifteen/lean/native/store/rule.py $s"; done
  for s in $A; do echo "zw $G/plana $G/rule_a.py $s"; done ) | xargs -P 5 -L 1 bash -c 'n=8; case $3 in A03) n=4;; DE2) n=6;; esac; BNP=$1 BNR=$2 '$Y' '$G'/bf.py '$G'/$0 $3 $n 2>&1 | sed "s/^/$0 /"'
echo END
