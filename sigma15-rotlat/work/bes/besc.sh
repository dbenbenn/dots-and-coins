set -e; cd /home/claude/claude/prove2me_workspace; O=""
for X in BesC BesW; do
[ .lake/build/lib/lean/Solutions/Sigma15R/$X.olean -nt Solutions/Sigma15R/$X.lean ] && [ -f /tmp/$X.o ] && { O="$O /tmp/$X.o"; continue; }
LEAN_PRIORITY=8 lake env lean -o .lake/build/lib/lean/Solutions/Sigma15R/$X.olean -i .lake/build/lib/lean/Solutions/Sigma15R/$X.ilean -c /tmp/$X.c Solutions/Sigma15R/$X.lean
lake env leanc -c -fPIC -O3 -DNDEBUG -DLEAN_EXPORTING -o /tmp/$X.o /tmp/$X.c; O="$O /tmp/$X.o"; done
lake env leanc -shared -o /tmp/libbes.so $O
