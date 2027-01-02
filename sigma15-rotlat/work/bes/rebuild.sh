#!/usr/bin/env bash
# rebuild.sh : builds every library of the bulk run (libpair, libpair2 ... 9, libbes) from the present sources into the new folder ~/.cache/rotlatX and compares it (SHA-256) with the one used.
# The linker adds the output folder to the run path if the library exists there already, so a library that was linked again over an older one differs in the run path only ("linked again"): it is linked a second time here too, and the
# folder name (same length) is put back. libbes was linked in /tmp, so it is linked there again from the new objects.
set -e; D=~/.cache/rotlatX; [ -e $D ] && { echo "$D exists"; exit 1; }; mkdir -p $D; H=$(dirname $(dirname $(realpath $0))); cd $H
sed "s#O=~/.cache/rotlatD;#O=$D;#; s/-P 4/-P 2/" bes/pso.sh > $D/pso.sh; grep -q "O=$D;" $D/pso.sh; echo 'echo "$L" > $O/objs$N' >> $D/pso.sh; sed "s#/tmp/#$D/#g" bes/besc.sh > $D/besc.sh
python3 - $D <<'P'
import sys,subprocess; sys.dont_write_bytecode=True; sys.path.insert(0,'pairs'); import pbulk as p
D=sys.argv[1]; P=p.PRE.replace('/','.'); first=p.closure([P+'BesQ']); run=lambda *a:subprocess.run(['bash',D+'/pso.sh',*a],check=True,stdout=subprocess.DEVNULL)
run()
for n,q in p.PROGS.items():
    top=[q['mod'],'BesTp'] if isinstance(q,dict) else [q[0],'BesSp']; new=[x for x in p.closure([P+m for m in top if m]) if x not in first]; run(n,*[x.split('.')[-1] for x in new if not x.endswith('.BesSp')])
P
bash $D/besc.sh
sha(){ sha256sum < $1 | cut -d' ' -f1; }
for n in '' 2 3 4 5 6 7 8 9; do b=$(sha pairs/libpair$n.so); a=$(sha $D/libpair$n.so); w=same
  if [ $a != $b ]; then w='same (linked again)'; (cd ~/claude/prove2me_workspace; lake env leanc -shared -o $D/libpair$n.so $(cat $D/objs$n)); sed -i "s#$D:#$HOME/.cache/rotlatD:#" $D/libpair$n.so; a=$(sha $D/libpair$n.so); fi
  [ $a = $b ] || w="DIFFERENT, used: $b"; echo "${n:-1} $a $w"; done
(cd ~/claude/prove2me_workspace; lake env leanc -shared -o /tmp/libbes.so $D/BesC.o $D/BesW.o); cp /tmp/libbes.so $D/libbes2.so
b=$(sha scans/libbes.so); a=$(sha $D/libbes.so); [ $a = $b ] || a=$(sha $D/libbes2.so); [ $a = $b ] && echo "scans $a same" || echo "scans $a DIFFERENT, used: $b"
