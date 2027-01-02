#!/usr/bin/env bash
# finish.sh : after `pbulk.py join pairs scans` has made FarB: copy FarB and the modules it imports from rotlat/pairs to rotlat/run, then assemble.sh (compiles RotFifteen).
# Stops if a module of the same name but other contents is in run/lib, or if the two FarData differ.
set -e; cd "$(dirname "$0")"; A=pairs; B=run
[ -f $A/lib/FarB.olean ] || { echo "no FarB in $A"; exit 1; }
cmp $A/src/FarData.lean $B/src/FarData.lean
declare -A seen; todo=(FarB); list=()
while [ ${#todo[@]} -gt 0 ]; do m=${todo[0]}; todo=("${todo[@]:1}"); [ -n "${seen[$m]}" ] && continue; seen[$m]=1
  [ -f $A/src/$m.lean ] || continue          # a workspace module
  list+=($m); [ -f $A/lib/$m.olean ] || { echo "not compiled: $m"; exit 1; }
  while read -r i; do todo+=("$i"); done < <(rg -o '^import +(\S+)' -r '$1' $A/src/$m.lean || true); done
echo "${#list[@]} modules below FarB"; printf '%s\n' "${list[@]}" | sort > $B/farb-mods.txt
for m in "${list[@]}"; do for s in lib:olean src:lean; do d=${s%%:*}; x=${s##*:}; f=$A/$d/$m.$x; g=$B/$d/$m.$x
  if [ -f $g ]; then cmp -s $f $g || { [ $m = FarData ] && [ $x = olean ] && echo "FarData.olean differs (same source): the one of run is kept" && continue; echo "another $g"; exit 1; }; else cp --reflink=auto $f $g; fi; done; done
bash assemble.sh data/z1.pt data/allow.json
