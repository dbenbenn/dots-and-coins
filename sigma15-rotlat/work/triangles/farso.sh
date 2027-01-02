#!/usr/bin/env bash
# farso.sh DIR : machine code of the check of the far triangles (Sigma15R/TriFP) as DIR/so/far.so, to be loaded after DIR/libsto.so (lean/native/store/libsto.sh). TriFP must have been compiled with `lean -c` into .lake/build/ir.
D=$(realpath $1); mkdir -p $D/{c,so}; cd ~/claude/prove2me_workspace; R=$(lake env lean --print-prefix)
lake env leanc -c -fPIC -O3 -DNDEBUG -DLEAN_EXPORTING -o $D/c/TriFP.o .lake/build/ir/Solutions/Sigma15R/TriFP.c || exit 1
nm -u $D/c/TriFP.o | awk 'NF==2{print $2}' | sort -u > $D/c/far.need
{ nm --defined-only $D/c/TriFP.o; nm -D --defined-only $D/libsto.so $R/lib/lean/*.so $R/lib/*.so* 2>/dev/null; } | awk 'NF==3{print $3}' | sort -u > $D/c/far.have
comm -23 $D/c/far.need $D/c/far.have > $D/c/far.miss
if rg -q '^(l_|lp_|_init|mathlib)' $D/c/far.miss; then echo "missing symbols:"; rg '^(l_|lp_|_init|mathlib)' $D/c/far.miss; exit 1; fi
{ echo '#include <lean/lean.h>'; rg '^(runtime_)?initialize_|^meta_initialize_' $D/c/far.miss | while read s; do echo "__attribute__((visibility(\"hidden\"))) lean_object* $s(uint8_t b) { return lean_io_result_mk_ok(lean_box(0)); }"; done; } > $D/c/far.stub.c
lake env leanc -shared -fPIC -O1 -o $D/so/far.so.part $D/c/TriFP.o $D/c/far.stub.c && mv $D/so/far.so.part $D/so/far.so && echo "far.so: $(($(wc -l < $D/c/far.stub.c)-1)) empty initializers"
