#!/usr/bin/env bash
# mkdata.sh DIR [JOBS] : bytes of mkstore.py -> Lean data modules DIR/lib/Store*.olean (no compilation to C). A module that exists is kept, so an interrupted run resumes.
set -e; D=$1; J=${2:-6}; W=~/claude/prove2me_workspace; mkdir -p $D/lib $D/src
LEN=$(python3 -c "import json;m=json.load(open('$D/meta.json'));print(1024*(4+17*m['nb']))")
L=(); mod(){ # name file chunk count per module
  local n=$1 f=$2 c=$3 k=$4 s=$(stat -c %s $2) i=0 o=0
  while ((o<s)); do local r=$(( (s-o+c-1)/c )); ((r>k)) && r=$k
    printf 'import Solutions.Sigma15.StoR\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\nnamespace SigmaFifteen.Sto.Data\ndef %s%d : Array Nat := nat_files%% "%s" %d %d %d\nend SigmaFifteen.Sto.Data\n' $n $i $f $o $c $r > $D/src/Store$n$i.lean; L+=(Store$n$i); o=$((o+r*c)); i=$((i+1)); done; eval N$n=$i; }
mod Tv $D/tv.bin 787200 64; mod Rz $D/rz.bin $LEN 160; # the index in pieces of 4096 bytes: this module is also compiled to C (onepass.py), where long literals take quadratic time
printf 'import Solutions.Sigma15.StoR\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\nnamespace SigmaFifteen.Sto.Data\ndef ixN : Array Nat := nat_files%% "%s" 0 4096 %d\n@[noinline] def Ix0 : Array Nat := #[ixN.foldr (fun x a => a <<< 32768 + x) 0]\nend SigmaFifteen.Sto.Data\n' $D/ix.bin $(( ($(stat -c %s $D/ix.bin)+4095)/4096 )) > $D/src/StoreIx0.lean; L+=(StoreIx0)
cd $W; P=$(lake env printenv LEAN_PATH)
export LEAN_PATH=$P D LEAN_PRIORITY=8
printf '%s\n' "${L[@]}" | xargs -P $J -I{} sh -c 'test -s $D/lib/{}.olean || { LEAN_PATH=$LEAN_PATH lean --root=$D/src -j1 -o $D/lib/{}.tmp $D/src/{}.lean && mv $D/lib/{}.tmp $D/lib/{}.olean; }'
{ for m in "${L[@]}"; do echo "import $m"; done; echo 'namespace SigmaFifteen.Sto.Data'
python3 - $D $NTv $NRz $LEN <<'P'
import json,sys
D,a,b,l=sys.argv[1:]; m=json.load(open(D+'/meta.json'))
j=lambda n,k:' ++ '.join('%s%d'%(n,i) for i in range(int(k)))
print('@[noinline] def raw : Raw where\n  Y := #%s\n  oT := %d\n  w := %d\n  nb := %d\n  ix := thunks %d Ix0\n  tv := thunks 787200 (%s)\n  rz := thunks %s (%s)'%(m['Y'],m['oT'],m['w'],m['nb'],4*m['pairs'],j('Tv',a),l,j('Rz',b)))
P
echo 'end SigmaFifteen.Sto.Data'; } > $D/src/Store.lean
LEAN_PATH=$P:$D/lib lean --root=$D/src -j2 -o $D/lib/Store.olean $D/src/Store.lean
