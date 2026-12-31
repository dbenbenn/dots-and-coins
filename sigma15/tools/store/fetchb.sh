#!/usr/bin/env bash
# finished pair files of beelink -> /tmp/sigma15-native/fin (olean of a file only after its rows), then all rows -> cols/final.npz
B=beelink:jobs/sigma15-pairs-b; F=/tmp/sigma15-native/fin; cd ~/claude/disk42-search/fifteen
N=$(ssh beelink 'cd ~/jobs/sigma15-pairs-b/lib; ls One*.olean' | sed 's/^One//;s/.olean$//' | rg -v '^s|^U')
for n in $N; do [ -f $F/lib/One$n.olean ] || { rsync -a $B/row/$n.key $B/row/$n.row $F/row/ && rsync -a $B/lib/Str$n.olean $F/lib/ && rsync -a $B/lib/One$n.olean $F/lib/ && echo "fetched $n"; }; done
[ "${1:-}" = only ] || .pyenv/bin/python3 lean/native/store/sample.py $F lean/native/store/cols/final.npz box/tab/g16/KEEP-T.pt
