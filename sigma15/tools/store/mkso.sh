#!/usr/bin/env bash
# mkso.sh DIR OUT MODULE.. : Lean modules of DIR/src compiled to machine code: DIR/lib/M.olean, DIR/c/M.c, and one library DIR/so/OUT.so with all of them. Constants of these modules are computed once, when a
# program that imports them starts (they run natively, before that program is read). DEPS: libraries of DIR/so that they need (names without .so). A module is compiled again when its source or libsto.so is newer (the machine code can contain inlined definitions of the checker, so it must never be older than these). Exits with an error if a symbol other than an initializer is missing.
D=$(realpath $1); O=$2; shift 2; mkdir -p $D/{c,so,lib}; cd ~/claude/prove2me_workspace; export LEAN_PRIORITY=8; P=$(lake env printenv LEAN_PATH); [ -d $D/olean ] && P=$D/olean:$P
L=(--load-dynlib=$D/libsto.so); for d in $DEPS; do L+=(--load-dynlib=$D/so/$d.so); done; o=()
for m in "$@"; do
  [ $D/c/$m.o -nt $D/src/$m.lean -a $D/c/$m.o -nt $D/libsto.so -a -s $D/lib/$m.olean ] || { LEAN_PATH=$P:$D/lib lean -j${TH:-4} --root=$D/src "${L[@]}" -o $D/lib/$m.olean.part -c $D/c/$m.c $D/src/$m.lean && lake env leanc -c -fPIC -O1 -DNDEBUG -DLEAN_EXPORTING -o $D/c/$m.o $D/c/$m.c && mv $D/lib/$m.olean.part $D/lib/$m.olean; } || exit 1
  o+=($D/c/$m.o)
done
R=$(lake env lean --print-prefix)
nm -u "${o[@]}" | awk 'NF==2{print $2}' | sort -u > $D/c/$O.need
{ nm --defined-only "${o[@]}"; nm -D --defined-only $D/libsto.so $(for d in $DEPS; do echo $D/so/$d.so; done) $R/lib/lean/*.so $R/lib/*.so* 2>/dev/null; } | awk 'NF==3{print $3}' | sort -u > $D/c/$O.have
comm -23 $D/c/$O.need $D/c/$O.have > $D/c/$O.miss
# modules with theorems only: nothing of them is used here (else the next line stops), so their initializers may be empty
if rg -q '^(l_|lp_|_init|mathlib)' $D/c/$O.miss; then echo "missing symbols:"; rg '^(l_|lp_|_init|mathlib)' $D/c/$O.miss | head; exit 1; fi
{ echo '#include <lean/lean.h>'; rg '^(runtime_)?initialize_|^meta_initialize_' $D/c/$O.miss | while read s; do echo "__attribute__((visibility(\"hidden\"))) lean_object* $s(uint8_t b) { return lean_io_result_mk_ok(lean_box(0)); }"; done; } > $D/c/$O.stub.c
lake env leanc -shared -fPIC -O1 -o $D/so/$O.so.part "${o[@]}" $D/c/$O.stub.c && mv $D/so/$O.so.part $D/so/$O.so && echo "$O.so: $(wc -l < $D/c/$O.stub.c) lines of empty initializers"
