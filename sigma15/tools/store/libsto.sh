#!/usr/bin/env bash
# libsto.sh OUT.so : machine code of the store, the triangle check, the pair checker, the runs of S and the check of bins (import closure of StoG, StoI, OneCell, and the definitions behind FiDec and StoK), from the C files that `lake build Solutions.Sigma15.StoK Solutions.Sigma15.StoF` left in the workspace.
# Of the modules with theorems only those with definitions of the check of bins are linked (list below); the initializers of the others are empty, and a function of theirs would abort: the script prints the names of these functions.
# Objects are kept in ${OBJ:-/tmp/sigma15-native/obj} and made again when the C file is newer. Symbols of Mathlib (used by theory modules only) get hidden stubs that abort: no other code sees them.
export LEAN_PRIORITY=8; O=${OBJ:-/tmp/sigma15-native/obj}; mkdir -p $O; cd ~/claude/prove2me_workspace
L=$(python3 - <<'P'
import re
seen=[]
def go(m):
    if m in seen: return
    seen.append(m)
    for x in re.findall(r'^import ((?:Solutions|Definitions)\.[\w.]+)',open(m.replace('.','/')+'.lean').read(),re.M): go(x)
[go('Solutions.Sigma15.'+m) for m in ('StoG','StoN','StoW','StoI','OneCell','NumEdgeS')]
seen+=['Solutions.Sigma15.'+m for m in 'NumX NumU NumTab NumFinS NumRevS NumBinS NumGridS NumColS NumColGS NumSharpS NumTabV FiS FiTab FiTabV FiBinS FiColS SxG0 FiDec StoK SxE3 Ex.FS Ex.NS'.split()]
print('\n'.join(dict.fromkeys(seen)))
P
)
C=$PWD/.lake/build/ir; export C O
one(){ c=$C/${1//.//}.c; o=$O/$1.o; [ $o -nt $c ] || { leanc -c -fPIC -O3 -DNDEBUG -DLEAN_EXPORTING -o $o.new $c && mv $o.new $o; }; }; export -f one
echo "$L" | xargs -P 8 -I{} lake env bash -c 'one {}' || exit 1
cd $O; F=$(echo "$L" | sed 's/$/.o/'); S=$(dirname "$(cd ~/claude/prove2me_workspace; lake env printenv LEAN_SYSROOT)")
R=$(cd ~/claude/prove2me_workspace; lake env lean --print-prefix)
nm -D --defined-only $R/lib/lean/*.so $R/lib/*.so* 2>/dev/null | awk 'NF==3{print $3}' | sort -u > have.txt; nm --defined-only $F | awk 'NF==3{print $3}' | sort -u >> have.txt; sort -u have.txt -o have.txt
nm -u $F | awk 'NF==2{print $2}' | sort -u | comm -23 - have.txt | rg '^(initialize_|l_|lp_|_init|mathlib|runtime_init)' > need.txt
{ echo '#include <lean/lean.h>'; echo 'extern void abort(void); extern int puts(const char*); extern int fflush(void*);'; while read s; do case $s in initialize_*|runtime_init*) echo "__attribute__((visibility(\"hidden\"))) lean_object* $s(uint8_t b) { return lean_io_result_mk_ok(lean_box(0)); }";; *) echo "__attribute__((visibility(\"hidden\"))) void $s(void) { puts(\"stub: $s\"); fflush(0); abort(); }";; esac; done < need.txt; } > stub.c
cd ~/claude/prove2me_workspace && lake env leanc -c -fPIC -O1 -o $O/stub.o $O/stub.c && cd $O && (cd ~/claude/prove2me_workspace; lake env bash -c "cd $O; leanc -shared -o '$1.new' $(echo $F) stub.o") && mv "$1.new" "$1"; rg -v '^initialize_' need.txt          # running programs keep the old file
