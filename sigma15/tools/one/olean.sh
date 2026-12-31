#!/usr/bin/env bash
# rebuild oleans of the One modules given
cd ~/claude/prove2me_workspace; export LEAN_PRIORITY=8
for x in "$@"; do lake env lean -o .lake/build/lib/lean/Solutions/Sigma15/$x.olean -i .lake/build/lib/lean/Solutions/Sigma15/$x.ilean Solutions/Sigma15/$x.lean || exit 1; done
