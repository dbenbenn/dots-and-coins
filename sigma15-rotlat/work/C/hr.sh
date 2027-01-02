#!/bin/bash
# hr.sh K z0 z1 single awm out : hard-root sample of one z cell with the final fits (P0 from the files)
K=$1; z0=$2; z1=$3; sg=$4; m=$5; out=$6
O=${7:-/home/claude/.cache/rotlatM/out}
f0=$O/$(cd $O; ls wd-$K-*.txt | awk -v z=$z0 -F'-' '{v=substr($3,1,length($3)-4); if ((v-z)^2<1e-12) print}')
f1=$O/$(cd $O; ls wd-$K-*.txt | awk -v z=$z1 -F'-' '{v=substr($3,1,length($3)-4); if ((v-z)^2<1e-12) print}')
a=$(python3 -c "print(round($z0*2**28), round($z1*2**28), round($z0*2**32), round($z1*2**32))")
python3 /home/claude/claude/disk42-search/fifteen/rotlat/C/hardroots.py $z0 $z1 $sg 1000 1000 ${8:-1} > $out.roots
cd /home/claude/.cache/rotlatC/hr; ROOTS=$out.roots AWM=$m ZSP=150 ZW=0 CAP=300000 LEAN_PRIORITY=8 nice ${HRBIN:-/home/claude/.cache/rotlatC/hr/protV2} $f0 $f1 7 $a 1 40 $sg 10 1 f > $out
echo "files $f0 $f1" >> $out
