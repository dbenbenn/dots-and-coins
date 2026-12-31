#!/usr/bin/env bash
G=/tmp/sigma15-native/gen; Y=~/claude/disk42-search/fifteen/.pyenv/bin/python3; cd ~/claude/disk42-search/fifteen
for s in DE3 DD4 A03 DD5 CA2 BB4 DE2 AA3 DC2 BB3 CB2 CC2 BB1 DD2 BA3 DC5 AA2 BA1 BB2 CC3 DC4 DC3 DD3 CB3 CB4 CB5 CC4 CC5 CA3 CA4 BA2 BB4x BB4y BB4z BB3x BB3y BB3z BB2x BB2y BB2z BB1x BB1y BB1z BA1x BA2x BA3x CB2y CB3y CB4y CB5y; do $Y $G/sets.py $G/zv $s 2>&1 | rg -i "error|missing" ; $Y -u $G/few.py $G/zv $s 6; case $s in A03|CA2|BB4|DE2|AA3|DC2|BB3|CB2|CC2|BB1|DD2|DC5|AA2) $Y $G/bn.py $G/zv $s 5 | sed 's/^/   /';; esac; done
