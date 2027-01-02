#!/usr/bin/env bash
# assemble.sh CERT.pt CONSTS.json [DIR] : near check, far check and final theorem for a certificate that passed dia.sh/cyc.sh and farcheck.py. DIR (default rotlat/run) is new; fifteen-run/final is only read. Every stage is kept: the same command resumes.
# One Lean process at a time, 8 threads. CONSTS.json: farcheck.py's constants (mkfar.py). The bounds of the far field (parts B, C, D) come as module FarB of DIR: theorem SigmaFifteen.FarR.Data.bounds : FarBounds farC.t1 farC.t2 farC.t3 farC.B farC.E farC.J
set -e; R=~/claude/disk42-search/fifteen; C=$(realpath $1); J=$(realpath $2); mkdir -p ${3:-$R/rotlat/run}; D=$(realpath ${3:-$R/rotlat/run}); F=~/claude/disk42-search/fifteen-run/final; H=$R/lean/native/store; P=$R/.pyenv/bin/python3
say(){ echo "=== $* $(date +%H:%M)"; }; cd $R; mkdir -p $D/{lib,src,log,so}; T=8
if [ ! -f $D/copy.ok ]; then for f in $F/lib/*.olean; do b=$(basename $f .olean); case $b in StoreCert|Fine|Tri[0-9]|Final|Fifteen|Audit) ;; *) cp --reflink=auto -n $f $D/lib/;; esac; done
  cp --reflink=auto $F/libsto.so $F/*.bin $F/meta.json $D/; cp --reflink=auto $F/so/xs.so $D/so/; touch $D/copy.ok; fi
[ -f $D/cert.pt ] || cp $C $D/cert.pt; cmp $C $D/cert.pt || { echo "another certificate in $D"; exit 1; }
export SRUN=~/claude/disk42-search/fifteen-run/srun SIDE=$R/box/tab/g41/T.pt.side.npz TH=8
if [ ! -f $D/diag.ok ]; then say "near check without proof"; mkdir -p $D/diag; bash rotlat/dia.sh $C $D/diag; rg -q '^FAIL' $D/diag/diag.txt && { echo "failing triples: stop"; exit 1; }
  cmp $D/diag/runs1.bin $F/runs1.bin; cmp $D/diag/runs.bin $F/runs.bin   # the runs of S must be the proved ones
  cp $D/diag/{cert.bin,diag.txt} $D/; sed "s#$D/diag/#$D/#g" $D/diag/src/StoreCert.lean > $D/src/StoreCert.lean; touch $D/diag.ok; fi
$P $H/mktri.py $D 8 10; rm -f $D/src/Final.lean $D/src/Fifteen.lean
$P rotlat/triangles/mkfar.py $C $J $D FarData; [ -f $D/so/far.so ] || bash rotlat/triangles/farso.sh $D
cat > $D/src/FarT.lean <<'E'
import StoreCert
import FarData
set_option maxHeartbeats 0
set_option autoImplicit false
namespace SigmaFifteen.FarR.Data
open SigmaFifteen.Sto SigmaFifteen.Sto.Data
def l2 : List (ℕ × ℕ) := [(0, cert.X.size - 1)]
theorem cov2 : coverF l2 cert.X.size = true := by native_decide
def chk : Bool := let D := dat raw.tab cert; far23 D cert farC && l2.all fun r => far1 D cert farC r.1 r.2
theorem chk_ok : chk = true := by native_decide
theorem f23 : far23 (dat raw.tab cert) cert farC = true := by
  have h := chk_ok
  unfold chk at h
  simp only [Bool.and_eq_true] at h
  exact h.1
theorem f1 : ∀ r ∈ l2, far1 (dat raw.tab cert) cert farC r.1 r.2 = true := by
  have h := chk_ok
  unfold chk at h
  simp only [Bool.and_eq_true] at h
  exact List.all_eq_true.1 h.2
end SigmaFifteen.FarR.Data
E
sed -i 's/^import FarData/import Solutions.Sigma15R.TriI\nimport FarData/' $D/src/FarT.lean
{ printf 'import Fine\n'; for i in 0 1 2 3 4 5 6 7; do echo "import Tri$i"; done; cat <<'E'
import FarT
import SAll
import PairAll
import Solutions.Sigma15.Ex.K0
set_option maxHeartbeats 0
set_option autoImplicit false
namespace SigmaFifteen.FarR
open SigmaFifteen.Sto SigmaFifteen.Sto.Data SigmaFifteen.Sto.Cert BundoNakai
theorem covNear : coverB (l0 ++ l1 ++ l2 ++ l3 ++ l4 ++ l5 ++ l6 ++ l7) cert.X.size = true := by native_decide
/-- one copy of the densest packing covers any 15 points, if the constants of the far field are bounds -/
theorem copy_if (B : FarBounds Data.farC.t1 Data.farC.t2 Data.farC.t3 Data.farC.B Data.farC.E Data.farC.J) (X : Finset Plane) (hX : X.card ≤ 15) :
    ∃ f : Plane ≃ᵢ Plane, (X : Set Plane) ⊆ f '' densestPacking := by
  have H : ∀ r ∈ l0 ++ l1 ++ l2 ++ l3 ++ l4 ++ l5 ++ l6 ++ l7, (dat raw.tab cert).run 10 r.1 r.2 = true ∧ (dat raw.tab cert).runT 10 r.1 r.2 = true := fun r hr => by
    simp only [List.mem_append] at hr
    rcases hr with (((((((hr | hr) | hr) | hr) | hr) | hr) | hr) | hr)
    · exact t0 r hr
    · exact t1 r hr
    · exact t2 r hr
    · exact t3 r hr
    · exact t4 r hr
    · exact t5 r hr
    · exact t6 r hr
    · exact t7 r hr
  refine copy_of_store (R := raw) (I := cert) (l := runs1) rfl rfl fine ?_ Sto.Data.one pairs_all strips_all Sto.corner covNear covNear (fun r hr => (H r hr).1) (fun r hr => (H r hr).2) B Data.f23 Data.cov2 Data.f1 X hX
  have := Num.const15; norm_num at this ⊢; exact this
end SigmaFifteen.FarR
#print axioms SigmaFifteen.FarR.copy_if
E
} > $D/src/CopyIf.lean
cat > $D/src/RotFifteen.lean <<'E'
import CopyIf
import FarB
/-- **One turned copy for fifteen points**: every set of at most 15 points is covered by the (open) unit disks of one turned and shifted copy of the densest packing -/
theorem exists_copy_of_densestPacking_of_card_le_fifteen (X : Finset BundoNakai.Plane) (hX : X.card ≤ 15) :
    ∃ f : BundoNakai.Plane ≃ᵢ BundoNakai.Plane, (X : Set BundoNakai.Plane) ⊆ f '' BundoNakai.densestPacking :=
  SigmaFifteen.FarR.copy_if SigmaFifteen.FarR.Data.bounds X hX
#print axioms exists_copy_of_densestPacking_of_card_le_fifteen
E
say "near and far triangles"; $P rotlat/batchr.py $D 1 $T StoreCert Fine Tri:0-7 FarData FarT CopyIf
[ -f $D/lib/FarB.olean ] || { say "FarB is missing: stop"; exit 0; }
$P rotlat/batchr.py $D 1 $T RotFifteen; cut -c1-400 $D/log/RotFifteen.txt | head -20; say END
