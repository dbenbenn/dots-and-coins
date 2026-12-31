#!/usr/bin/env bash
# chk.sh NAME : check a file of the workspace, errors only;  chk.sh -b NAMES : build
cd ~/claude/prove2me_workspace; export LEAN_PRIORITY=8
if [ "$1" = -b ]; then shift; timeout 560 lake build $(printf 'Solutions.Sigma15.%s ' "$@") 2>&1 | grep -E "^error|✖|successfully|build failed" | head -30; exit; fi
timeout 560 lake env lean -Dlinter.unusedVariables=false Solutions/Sigma15/$1.lean 2>&1 | awk '/: (error|info|warning)/{p=/: error/||/axioms/} /axioms/{p=1} p' | head -${2:-90}
