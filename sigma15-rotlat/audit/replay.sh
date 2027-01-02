#!/usr/bin/env bash
# replay.sh ROOT [JOBS]: kernel replay (as in lean/native/audit) of the modules below ROOT in rotlat/run that are new, i.e. not among the modules replayed for SigmaFifteen.fifteen, or whose compiled file differs from the one replayed then. Output replay.log; resumes.
cd "$(dirname "$0")"; A=../../lean/native/audit; D=$(realpath ../run); F=~/claude/disk42-search/fifteen-run/final/lib; W=~/claude/prove2me_workspace; P=$(cd $W; lake env printenv LEAN_PATH); export LEAN_PATH=$P:$D/lib LEAN_PRIORITY=8; cp -n $A/lean-toolchain .
lean --run $A/Replay.lean list $1 | sort > all.txt; sort $A/mods.txt > old.txt
comm -12 all.txt old.txt | while read m; do f=$D/lib/$m.olean; [ -f $f ] && [ -f $F/$m.olean ] && ! cmp -s $f $F/$m.olean && echo $m; done > changed.txt; for m in Fine; do rg -qx $m all.txt && echo $m >> changed.txt; done
{ comm -23 all.txt old.txt; cat changed.txt; } | sort -u > mods.txt; touch replay.log; rg '^OK' replay.log | awk '{print $2}' | sort > done.txt; comm -23 mods.txt done.txt > todo.txt; echo "below $1: $(wc -l < all.txt) modules, $(wc -l < mods.txt) new or changed, to do $(wc -l < todo.txt)"
xargs -P ${2:-1} -n 4 lean --run $A/Replay.lean < todo.txt >> replay.log 2>&1
echo "END ok $(rg -c '^OK' replay.log) fail $(rg -c '^FAIL' replay.log) of $(wc -l < mods.txt)" | tee -a replay.log
