#!/usr/bin/env bash
# build.sh DIR MAIN MODULES... : compile Mathlib-free modules and MAIN to a program DIR/MAIN.exe (with the workspace's toolchain)
cd "$1"; m=$2; shift 2; export LEAN_PATH=$PWD LEAN_PRIORITY=8; o=(); 
for x in "$@" $m; do if [ $x.lean -nt $x.o ] || [ ! -e $x.o ]; then lean -o $x.olean -c $x.c $x.lean || exit 1; leanc -O3 -DNDEBUG -c $x.c -o $x.o || exit 1; fi; o+=($x.o); done
leanc -O3 -o $m.exe "${o[@]}"
