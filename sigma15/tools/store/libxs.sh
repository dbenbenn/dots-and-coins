#!/usr/bin/env bash
# libxs.sh DIR : machine code of StoX and StoXs (files of pairs without some rectangles) as DIR/so/xs.so, from the C file that `lake build Solutions.Sigma15.StoXs` left; it needs DIR/libsto.so, which is not touched. run.sh loads it when it is there.
set -e; D=$(realpath $1); mkdir -p $D/so $D/c; cd ~/claude/prove2me_workspace; W=$PWD/.lake/build/ir/Solutions/Sigma15; o="$D/c/StoX.o $D/c/StoXs.o"
for m in StoX StoXs; do lake env leanc -c -fPIC -O3 -DNDEBUG -DLEAN_EXPORTING -o $D/c/$m.o $W/$m.c; done; R=$(lake env lean --print-prefix)
nm -u $o | awk 'NF==2{print $2}' | sort -u > $D/c/xs.need; { nm --defined-only $o; nm -D --defined-only $D/libsto.so $R/lib/lean/*.so $R/lib/*.so* 2>/dev/null; } | awk 'NF==3{print $3}' | sort -u > $D/c/xs.have
comm -23 $D/c/xs.need $D/c/xs.have > $D/c/xs.miss; if rg '^(l_|lp_|_init|mathlib)' $D/c/xs.miss; then echo "missing symbols"; exit 1; fi
{ echo '#include <lean/lean.h>'; rg '^(runtime_)?initialize_|^meta_initialize_' $D/c/xs.miss | while read s; do echo "__attribute__((visibility(\"hidden\"))) lean_object* $s(uint8_t b) { return lean_io_result_mk_ok(lean_box(0)); }"; done; } > $D/c/xs.stub.c
lake env leanc -shared -fPIC -O1 -o $D/so/xs.so.part $o $D/c/xs.stub.c; mv $D/so/xs.so.part $D/so/xs.so; ls -la $D/so/xs.so
