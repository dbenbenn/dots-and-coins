#!/usr/bin/env bash
# sref.sh THREADS [LIST] : -Sterm(r) by quadrature (sref.cpp = lean/native/proto/ref; 1500 x 400: within .005; 8000 x 1000 below .02) at the nodes of the S table: box/tab/sref.txt (r, value); goes on where it stopped
cd ~/claude/disk42-search/fifteen; O=box/tab/sref.txt; touch $O; N=$(mktemp)
./py - $O > $N <<'P'
import numpy as np,sys
l=[2*(i*i+i*j+j*j)**.5 for i in range(30) for j in range(30)]; l=sorted({round(x,10) for x in l if 1<x<56.01}); e=[-.02,-.008,-.003,-.001,0,.001,.003,.008,.02]
r=[*np.geomspace(.001,.3,120),*np.arange(.3,5,1/128),*np.arange(5,56.01,1/64),*[x+y for x in l for y in (e if x<16 else (-.004,-.0015,0,.0015,.004))]]; r=sorted({round(float(x),9) for x in r if x<=56.01}); done={round(float(t.split()[0]),9) for t in open(sys.argv[1]) if len(t.split())==2}
r=[x for x in r if x not in done]; rng=np.random.default_rng(0); r=[r[i] for i in rng.permutation(len(r))]
for q in ([x for x in r if x<.02],[x for x in r if x>=.02]):
    for i in range(0,len(q),40): print('8000 1000' if q[0]<.02 else '1500 400',*['%.9f'%x for x in q[i:i+40]])
P
if [ -n "$2" ]; then mv $N $2; exit; fi  # only the list of points still missing (for beelink: srefr.sh)
wc -l $N; while read -r n l a; do paste -d' ' <(tr ' ' '\n' <<<"$a") <(OMP_NUM_THREADS=$1 nice -n 15 box/tab/sref $n $l $a | awk '{print $NF}') >> $O; done < $N; rm $N; echo end; wc -l $O
