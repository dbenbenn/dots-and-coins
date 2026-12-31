#!/usr/bin/env bash
# remote.sh THREADS NAME ... : on beelink in ~/jobs/sigma15-tab : strings for the lists cache/NAME.txt (names from gram.py: s<na>_<nu>_<ns>_<far>_<P>_<DM>_<Q>_<hash>); restarts where it stopped
cd ~/jobs/sigma15-tab; [ strs -nt strs.cpp ] || g++ -O3 -ffast-math -march=native -fopenmp -o strs strs.cpp || exit 1
th=$1; shift; for k in "$@"; do IFS=_ read -r na nu ns far P DM Q h <<< "${k#s}"; echo "== $k"; nice -n 10 ./strs cache/$k.txt cache/$k.bin $na $nu $ns $far $th $P $DM $Q || exit 1; done
