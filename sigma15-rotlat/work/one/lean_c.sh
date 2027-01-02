#!/usr/bin/env bash
# c.sh NAME [x]: compile Solutions/Sigma15R/NAME.lean, with x also machine code
set -e; mkdir -p /tmp/oneb; cd /home/claude/claude/prove2me_workspace; n=$1; L=.lake/build/lib/lean/Solutions/Sigma15R; mkdir -p $L
LEAN_PRIORITY=8 lake env lean ${LEANX:-} -o $L/$n.olean -i $L/$n.ilean ${2:+-c /tmp/oneb/$n.c} Solutions/Sigma15R/$n.lean
if [ -n "$2" ]; then lake env leanc -c -fPIC -O3 -DNDEBUG -DLEAN_EXPORTING -o /tmp/oneb/$n.o /tmp/oneb/$n.c; fi
