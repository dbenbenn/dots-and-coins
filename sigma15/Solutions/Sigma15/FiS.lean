import Solutions.Sigma15.NumSpec
import Solutions.Sigma15.NumEdgeS
/-!
# Finer directions for the geometry of the bins (generated from Num*.lean by native/gen/mkfi.py)

`Fi*.lean` are the files `Num*.lean` about the pieces of a bin with 196608 instead of 3072 directions; everything that does not depend on this number is shared with `Num`.
The table has only the directions from `0` to `π / 6`. The strings are computed with the old table: the files here end in facts about the boxes (`FiCol.colGeo_ok`), which do not mention a table.
-/
set_option autoImplicit false
namespace SigmaFifteen.NumF
open SigmaFifteen.Num
/-- number of directions of a full turn -/
def NA : ℕ := 196608
/-- ... that is, `FI` for one of the table of `Num` -/
def FI : ℕ := 64
/-- `2 π / NA` at scale `2 ^ 40` -/
def STEP : ℕ := 35138119
/-- cosine and sine (plus `2 ^ 28`) of the table angle `a`, 30 bits each -/
def entry (tab a : ℕ) : ℕ := (tab >>' (60 *' (a %' NA))) %' 1152921504606846976
/-- the entries from `0` to `π / 6` are near cosine and sine -/
def TabOK (tab : ℕ) : Prop := ∀ a < 16385, entry tab a % 1073741824 ≤ 536870912 ∧ entry tab a / 1073741824 ≤ 536870912 ∧
  |((entry tab a % 1073741824 : ℕ) : ℝ) - 2 ^ 28 - 2 ^ 28 * Real.cos (2 * Real.pi * a / NA)| ≤ 1 ∧
  |((entry tab a / 1073741824 : ℕ) : ℝ) - 2 ^ 28 - 2 ^ 28 * Real.sin (2 * Real.pi * a / NA)| ≤ 1
/-- error of `arctan (k / 2 ^ 40)` against `uh` table angles, unit `2 ^ (- 40)` -/
def atE (k uh : ℕ) : ℕ :=
  (adist (15 *' k *' (U80 *' U80) +' 3 *' (k *' k *' k *' k *' k)) (5 *' (k *' k *' k) *' U80 +' 15 *' uh *' STEP *' (U80 *' U80)) +'
    3 *' (k *' k *' k *' k *' k *' k *' k) /' U80) /' (15 *' (U80 *' U80)) +' uh +' 2
/-- error of the angles at the ends, from the values of `V` there; `8192`: the table -/
def endE (T k uh : ℕ) (p q : Int) : ℕ :=
  nmax (Int.natAbs (Int.add (Int.mul p (Int.ofNat (U80 -' T *' k))) (Int.neg (Int.ofNat ((T +' k) *' U80)))) /' (U80 -' T *' k))
    (Int.natAbs (Int.add (Int.mul q (Int.ofNat (U80 +' T *' k))) (Int.neg (Int.ofNat ((T -' k) *' U80)))) /' (U80 +' T *' k)) +' 8193 +' atE k uh
/-- the polynomial `V` of the tangent -/
def tanChk (V : List Int) (P : List Int) (T uh la ld : ℕ) (H : EdgeH) : Bool :=
  (fun p q => (fun E wl wh => Nat.ble (H.m0 +' 2 *' E) (Int.toNat q) && Nat.ble (Int.toNat p +' 2 *' E) H.m1 && Nat.ble 1 (Int.toNat p) && Nat.ble 1 wl &&
      Nat.ble ((U80 +' H.m1 *' H.m1) *' (bd1 (addL (mulL (derL V) (addL (smL ld P) [Int.neg (Int.ofNat (la *' U80))])) (negL (smL (H.c *' ld) P))) +' wh *' E)) (H.et *' U80 *' wl))
      (endE T H.k uh p q) (ld *' (U80 +' H.m0 *' H.m0) -' la *' U80) (ld *' (U80 +' H.m1 *' H.m1) -' la *' U80))
    (valP V) (valM V) &&
  Nat.ble H.k T && Nat.ble (3 *' T) (2 *' U40) && Nat.ble (3 *' H.k) (2 *' U40) && Nat.ble (3 *' H.m1) (2 *' U40) &&
  leZ (H.m0 +' sabs (tlG V)) (hdG (Int.ofNat 0) V) && geZ (Int.add (hdG (Int.ofNat 0) V) (Int.ofNat (sabs (tlG V)))) H.m1
/-- `2^39 (tan u1 - tan u0 - (l / ld) (u1 - u0))` for the directions with the entries `e0`, `e1`, `2 uh` apart, from above and from below (`FiAr.ar_ok`) -/
def arU (e0 e1 uh l ld : ℕ) : ℕ := (fun Xl Xh => (fun Er => (fun A => uh *' (STEP +' 1) *' (A *' ld -' l *' 1152921504606846976) /' (ld *' 1152921504606846976) +' 1)
    ((1152921504606846976 -' Xl +' Er) *' 72057594037927936 /' ((e0 %' 1073741824 -' 268435457) *' (e1 %' 1073741824 -' 268435457)) +' 1)) (Xh *' uh *' (STEP +' 1) /' 1099511627776 +' 1))
  (2 *' uh *' uh *' (STEP -' 1) *' (STEP -' 1) /' 3145728) (2 *' uh *' uh *' (STEP +' 1) *' (STEP +' 1) /' 3145728 +' 1)
def arD (e0 e1 uh l ld : ℕ) : ℕ := (fun Xh => (fun Er => (fun A => uh *' (STEP -' 1) *' (A *' ld -' l *' 1152921504606846976) /' (ld *' 1152921504606846976))
    ((1152921504606846976 -' (Xh +' Er)) *' 72057594037927936 /' ((e0 %' 1073741824 -' 268435455) *' (e1 %' 1073741824 -' 268435455)))) (Xh *' uh *' (STEP +' 1) /' 1099511627776 +' 1))
  (2 *' uh *' uh *' (STEP +' 1) *' (STEP +' 1) /' 3145728 +' 1)
/-- the area -/
def arChk (e0 e1 uh la ld v0 v1 : ℕ) : Bool := Nat.ble 1 v0 && Nat.ble v0 (arD e0 e1 uh la ld) && Nat.ble (arU e0 e1 uh la ld) v1
/-- the check with the center's tangent `T` and the polynomials given -/
def edgeC (b bM : Box) (uh la ld T : ℕ) (H : EdgeH) (V : List Int) : Bool :=
  (fun P => tanChk V P T uh la ld H &&
    (fun X Y Q XM YM QM => frmE b X Y Q && frmE bM XM YM QM && Nat.beq (ceP QM 0) 268435456 && Nat.beq (ceN QM 0 +' (lin1 QM +' quad2 QM)) 0 &&
      pChk XM YM V P [[Int.ofNat U80]] 1 H.m0 H.m1 H.et H.exM bM.eY &&
      (fun σ => qChk Q σ (2 *' ld) H.m1 H.et b.eq && pChk X Y V P σ (2 *' ld) H.m0 H.m1 H.et H.ex b.eY)
        [addL (smL ld P) [Int.ofNat (la *' U80)], addL (smL ld P) [Int.neg (Int.ofNat (la *' U80))]])
    (bias b.Yx) (bias b.Yy) (bias b.Q) (bias bM.Yx) (bias bM.Yy) (bias bM.Q)) (onep V)
/-- **The check of a cut piece**: `b` box of the points, `bM` box of their directions, area between `v0` and `v1` (unit `1 / (√3 2 ^ 40)`) -/
def edgeChk (tab : ℕ) (b bM : Box) (uc uh la ld v0 v1 : ℕ) (H : EdgeH) : Bool :=
  Nat.ble 1 uh && Nat.ble uh uc && Nat.ble (uc +' uh) 16384 && Nat.ble 1 ld && Nat.ble ld la &&
  arChk (entry tab (uc -' uh)) (entry tab (uc +' uh)) uh la ld v0 v1 &&
  (fun e => Nat.ble 268435457 (e %' 1073741824) && Nat.ble 268435456 (e /' 1073741824) &&
    (fun T => edgeC b bM uh la ld T H (addL [Int.ofNat T] H.nu)) (((e /' 1073741824 -' 268435456) <<' 40) /' (e %' 1073741824 -' 268435456))) (entry tab uc)
/-- `bM` is the box of the directions `uc - uh, …, uc + uh`, its distance is the constant `1` -/
def unitChk (tab : ℕ) (bM : Box) (uc uh : ℕ) : Bool :=
  (fun X Y Q e th => Nat.ble 268435456 (e %' 1073741824) && Nat.ble 268435456 (e /' 1073741824) &&
    frmE bM X Y Q && Nat.beq (ceP Q 0) 268435456 && Nat.beq (ceN Q 0 +' (lin1 Q +' quad2 Q)) 0 &&
    Nat.beq (ceN X 0 +' ceP X 7 +' ceA X 8 +' ceP X 14 +' ceA X 15 +' ceA X 16 +' (ceN Y 0 +' ceN Y 7 +' ceA Y 8 +' ceP Y 14 +' ceA Y 15 +' ceA Y 16)) 0 &&
    Nat.ble th 67108864 && Nat.ble (adist (uh *' STEP) (th *' 4096)) 2048 &&
    unitP (e %' 1073741824 -' 268435456) (e /' 1073741824 -' 268435456) th bM.eY (ceP X 0) (ceN X 7) (ceN X 14) (ceP Y 0) (ceP Y 7) (ceN Y 14))
    (bias bM.Yx) (bias bM.Yy) (bias bM.Q) (entry tab uc) ((uh *' STEP +' 2048) /' 4096)
end SigmaFifteen.NumF
