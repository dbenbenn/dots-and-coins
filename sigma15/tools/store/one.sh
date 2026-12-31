#!/usr/bin/env bash
# one.sh DIR NAME SET : one file of pairs in one pass: strings (Str), their library, then the file (One) -> DIR/lib/OneNAME.olean. The grid and the set need DIR/so/SET.so (mkso.sh DIR SET StoreY Grid.. SetSET). TH: threads
D=$(realpath $1); N=$2; S=$3; H=$(cd "$(dirname "$0")"; pwd)
DEPS="$S" bash $H/mkso.sh $D Str$N Str$N || exit 1
cd ~/claude/prove2me_workspace; P=$(lake env printenv LEAN_PATH); [ -d $D/olean ] && P=$D/olean:$P; export LEAN_PRIORITY=8
LEAN_PATH=$P:$D/lib lean -j${TH:-8} --root=$D/src --load-dynlib=$D/libsto.so --load-dynlib=$D/so/$S.so --load-dynlib=$D/so/Str$N.so -o $D/lib/One$N.olean.part $D/src/One$N.lean && mv $D/lib/One$N.olean.part $D/lib/One$N.olean
