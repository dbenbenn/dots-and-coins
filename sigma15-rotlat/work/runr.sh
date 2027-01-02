#!/usr/bin/env bash
# run.sh DIR MODULE [olean] (environment TH: threads) : Lean on DIR/src/MODULE.lean with the store of DIR and the machine code DIR/libsto.so; with a third argument, `olean`, the result is kept in DIR/lib/MODULE.olean (drive.py: `olean.part`)
D=$(realpath $1); M=$2; cd ~/claude/prove2me_workspace; P=$(lake env printenv LEAN_PATH); export LEAN_PRIORITY=8
[ -d $D/olean ] && P=$D/olean:$P
LEAN_PATH=$P:$D/lib exec lean -j${TH:-8} --root=$D/src --load-dynlib=$D/libsto.so $(for s in xs far; do [ -f $D/so/$s.so ] && echo --load-dynlib=$D/so/$s.so; done) ${3:+-o $D/lib/$M.$3} $D/src/$M.lean
