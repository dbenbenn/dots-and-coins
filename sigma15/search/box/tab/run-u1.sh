set -e; cd ~/claude/disk42-search/fifteen; export TH=8 REMOTE=14 SLOSS=.5 NODES=old
./py box/tab/redo.py box/tab/g3 A0 2
POOL=40000 bash box/tab/round.sh box/tab/g3 t8 u1 1500 .05 .015
AB=-.2 ./py box/tab/wts.py box/tab/g3 box/tab/g3/u1 .1
