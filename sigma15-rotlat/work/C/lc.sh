#!/bin/sh
# lc.sh X : compile Solutions/Sigma15R/X.lean
cd /home/claude/claude/prove2me_workspace && LEAN_PRIORITY=8 lake env lean -M 7000 -o .lake/build/lib/lean/Solutions/Sigma15R/$1.olean -i .lake/build/lib/lean/Solutions/Sigma15R/$1.ilean Solutions/Sigma15R/$1.lean
