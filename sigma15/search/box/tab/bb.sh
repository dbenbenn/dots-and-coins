#!/usr/bin/env bash
# bb.sh DIR CERT TARGET [SECS THREADS FCAP] : branch and bound of CERT.pt against DIR/T.pt over all triangles (CT = .03 between the two programs); unresolved boxes become training triangles DIR/bb_CERTNAME.hard.npz. FCAP=0: complete, no give-up
set -e; cd ~/claude/disk42-search/fifteen; D=$1; C=$2; T=$3; S=${4:-120}; N=${5:-8}; F=${6:-20}; B=$D/x_$(basename $C).bin; t=$(mktemp -d); [ "$F" = 0 ] && F=1000000000
SLOSS=.5 ./py box/tab/export3.py $D/T.pt $C.pt $B | tail -1 | cut -c1-200
for p in bbt thint; do CT=.03 RT=1 CAP=${CAP:-30000000} FCAP=$F DUMP=$t/$p.txt nice -n 10 box/tab/$p $B $T ${S} $N | cut -c1-160; done
./py box/tab/dump2hard.py $D/bb_$(basename $C).hard.npz $D/NS.npy $t/bbt.txt $t/thint.txt; rm -r $t $B
