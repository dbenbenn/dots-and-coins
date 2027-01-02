#!/usr/bin/env bash
# recheck.sh LIBDIR : computes a sample of the parts again on this machine with the libraries of LIBDIR (made by bes/rebuild.sh) and compares the compiled files byte by byte with the ones used; last, a control that must be REFUSED. Output recheck.log.
cd "$(dirname "$0")/.."; L=$(realpath $1); O=$(mktemp -d); W=~/claude/prove2me_workspace; export LEAN_PRIORITY=8
export ELAN_TOOLCHAIN=$(cat $W/lean-toolchain); LP=$(cd $W; lake env printenv LEAN_PATH):$PWD/pairs/lib; go(){ LEAN_PATH=$LP LEAN_NUM_THREADS=8 lean -j 8 --load-dynlib=$L/$1 -R $2 -o $O/$3.olean $2/$3.lean > $O/$3.txt 2>&1; }
while read -r m lib dir; do t=$SECONDS; go $lib $PWD/$dir/src $m; if cmp -s $O/$m.olean $dir/lib/$m.olean; then echo "SAME $m $lib $((SECONDS-t)) s"; else echo "DIFFERENT $m $lib $((SECONDS-t)) s: $(head -c 300 $O/$m.txt)"; fi; done <<'P'
PkB_E13_0 libpair.so pairs
PkB_J43_0 libpair.so pairs
PkB_E27_22 libpair2.so pairs
PkB_J90_22 libpair3.so pairs
PkB_J101_22 libpair4.so pairs
PkB_E34_22 libpair4.so pairs
PkB_J82_1 libpair6.so pairs
PkB_J92_22 libpair6.so pairs
PkB_Jz536865543_139587_42 libpair8.so pairs
PkB_J81_1 libpair9.so pairs
BkB_E0_P0 libbes.so scans
BkB_J4_J0 libbes.so scans
BkB_J5_J2 libbes.so scans
P
mkdir -p $O/c; sed 's/theorem ok_0/theorem ctl/; s/(Q.tasksOf 0 22 1)/[(41, 163, 1)]/' pairs/src/PkB_Ez536865543_139587_0.lean > $O/c/Ctl.lean; grep -c '41, 163, 1' $O/c/Ctl.lean; go libpair4.so $O/c Ctl; echo "control, must be refused: $(grep -o 'evaluated that the proposition' $O/Ctl.txt || echo NOT REFUSED) $(tail -n 1 $O/Ctl.txt | cut -c1-80)"; echo "END recheck"; rm -r $O
