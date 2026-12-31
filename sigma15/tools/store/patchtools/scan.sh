# scan.sh DIR CERT1 CERT2 [N] : fetch rows, table DIR/T.pt, mining with both certificates, cells to be patched -> DIR/need.json
cd ~/claude/disk42-search/fifteen; D=$1; T=/tmp/sigma15-native; mkdir -p $D; date +%H:%M
if [ ! -f $D/T.pt ]; then timeout 900 bash lean/native/store/fetchb.sh only; .pyenv/bin/python3 lean/native/store/onepass.py export $T/fin $T/all.npz || exit 1
./py box/tab/rows.py box/tab/g16/KEEP-T.pt $D $T/all.npz && ./py box/tab/sidelean.py box/tab/g12/T.pt.side.npz $D/T.pt.side.npz || exit 1; fi; date +%H:%M
cp $T/pool1.hard.npz $D/pool.hard.npz; i=0; for c in $2 $3; do i=$((i+1)); SLOSS=.5 ./py box/tab/mine.py $D/T.pt $c $D/m$i.hard.npz ${4:-6000000} $i > $D/m$i.txt; head -4 $D/m$i.txt; done; date +%H:%M
./py box/tab/ev.py $D/T.pt $2 $3 "$D/*.hard.npz"; LA=9 ./py $T/cellsneed.py $2 $D/T.pt box/tab/g16/KEEP-T.pt $T/all.npz ${LEV:-0} $D/need.json; date +%H:%M; echo SCANEND
