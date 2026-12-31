#!/usr/bin/env bash
# check.sh BIN "TARGETS" [THREADS] [SECS]: both box counts for each target
cd $(dirname $0)/../..; export CT=${CT:-.1} RT=${RT:-1}; th=${3:-8}; s=${4:-40}; for t in $2; do echo "== target $t"; nice -n 15 box/tab/bbt $1 $t $s $th | grep -E 'leaves before|^target|unresolved [1-9]|capped' | head -${LN:-6}; nice -n 15 box/tab/thint $1 $t $s $th | grep -E '^thin|unresolved:' | head -${LN:-6}; done
