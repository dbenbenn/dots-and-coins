#!/usr/bin/env bash
# check.sh BIN "TARGETS" [THREADS]: both box counts for each target, summary lines
export CT=${CT:-.1} RT=${RT:-1}; th=${3:-6}; for t in $2; do echo "== target $t"; timeout 100 nice -n 15 box/bb15 $1 $t 25 $th | grep -E 'leaves before|^target|unresolved [1-9]' | head -4; timeout 100 nice -n 15 box/thin $1 $t 25 $th | grep -E '^thin|unresolved:' | head -5; done
