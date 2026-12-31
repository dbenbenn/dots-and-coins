#!/usr/bin/env bash
# replay.sh [JOBS]: kernel replay of every module of mods.txt (closure of Fifteen outside Mathlib) against the compiled files of fifteen-run/final. Output: replay.log, one line per module. Resumes: modules with an OK line are skipped.
cd "$(dirname "$0")"; D=~/claude/disk42-search/fifteen-run/final; P=$(cd ~/claude/prove2me_workspace; lake env printenv LEAN_PATH); export LEAN_PATH=$P:$D/lib LEAN_PRIORITY=8
touch replay.log; rg '^OK' replay.log | awk '{print $2}' | sort > done.txt; sort mods.txt | comm -23 - done.txt > todo.txt; echo "to do $(wc -l < todo.txt)"
xargs -P ${1:-3} -n 4 lean --run Replay.lean < todo.txt >> replay.log 2>&1
echo "END ok $(rg -c '^OK' replay.log) fail $(rg -c '^FAIL' replay.log) of $(wc -l < mods.txt)" | tee -a replay.log
