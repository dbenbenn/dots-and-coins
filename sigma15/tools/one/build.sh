#!/usr/bin/env bash
# build.sh : olean, C and object files of the compiled definitions from the workspace's sources, the plugin build/libSolutions_Sigma15_OneCell.so and the program build/bench
# use: LEAN_PATH as printed by `env.sh`; `lean --plugin=build/libSolutions_Sigma15_OneCell.so FILE` evaluates with the compiled code
set -e; cd "$(dirname "$0")"; W=~/claude/prove2me_workspace; mkdir -p build; B=$PWD/build; export LEAN_PRIORITY=8; cd $W
for x in OneLine OneMod OneLns OneWt OneCell; do s=Solutions/Sigma15/$x
  if [ $s.lean -nt $B/$x.o ]; then lake env lean -o .lake/build/lib/lean/$s.olean -i .lake/build/lib/lean/$s.ilean -c $B/$x.c $s.lean; leanc -O3 -DNDEBUG -march=native -fPIC -DLEAN_EXPORTING -c $B/$x.c -o $B/$x.o; fi; done
O='OneLine.o OneMod.o OneLns.o OneWt.o OneCell.o'
for m in Bench Gen; do lake env lean --root=$B/.. -c $B/$m.c $B/../$m.lean; (cd $B; leanc -O3 -c $m.c -o $m.o; leanc -O3 -o ${m,,} $m.o $O); done; cd $B; gcc -shared -o libSolutions_Sigma15_OneCell.so OneLine.o OneMod.o OneLns.o OneWt.o OneCell.o
