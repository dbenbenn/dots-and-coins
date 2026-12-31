import Solutions.Sigma15.PrDefS
/-!
# The compiled checker for pairs: faster code for `digOK`, equal to it (`@[csimp]`: the compiler takes it, the proofs see `digOK`)
For `t = 0` a factor `2 ^ 20` cancels in `q4`; without it all numbers stay below `2 ^ 31`, where `Int` needs no big numbers.
-/
set_option autoImplicit false
namespace SigmaFifteen.Pr

/-- `q4 D 0 .. / 2 ^ 20` -/
@[inline] def q40 (D d1 d2 d3 d4 ed : Int) : Int :=
  let hi := max (max d1 d2) (max d3 d4)
  let lo := min (min d1 d2) (min d3 d4)
  4 * max (max (d1 * (D - d1)) (d2 * (D - d2))) (max (d3 * (D - d3)) (d4 * (D - d4))) + (hi - lo) * (hi - lo) + 4 * (ed * max (iabs (D - 2 * lo)) (iabs (D - 2 * hi)))

theorem q4_zero (D d1 d2 d3 d4 e1 e2 e3 e4 ed ee : Int) : q4 D 0 d1 d2 d3 d4 e1 e2 e3 e4 ed ee = 1048576 * q40 D d1 d2 d3 d4 ed := by
  have f : ∀ d : Int, D * (1048576 * d) - 1024 * d * (1024 * d) = 1048576 * (d * (D - d)) := fun d => by grind
  have hm : ∀ a b : Int, max (1048576 * a) (1048576 * b) = 1048576 * max a b := fun a b => by omega
  have h1 : ∀ a b : Int, max (1024 * a) (1024 * b) = 1024 * max a b := fun a b => by omega
  have h2 : ∀ a b : Int, min (1024 * a) (1024 * b) = 1024 * min a b := fun a b => by omega
  have h3 : ∀ a : Int, iabs (1024 * D - 2 * (1024 * a)) = 1024 * iabs (D - 2 * a) := fun a => by unfold iabs; omega
  simp only [q4, q40, Int.zero_mul, Int.add_zero, f, hm, h1, h2, h3]
  grind

/-- `vOK U D 0 w (2 ^ 20 q)`; the test with natural numbers, which are small up to `2 ^ 63` -/
@[inline] def vOK0 (U D w q : Int) : Bool :=
  decide (0 ≤ w) && (decide (U ≤ 2 * w) || (if 0 ≤ q then let a := U.natAbs; let b := D.natAbs * w.natAbs; decide (a * a * q.natAbs ≤ 4 * (b * b)) else true))
theorem vOK_zero (U D w q : Int) : vOK U D 0 w (1048576 * q) = vOK0 U D w q := by
  have e : (U * U * (1048576 * q) ≤ 4 * 1048576 * (D * D) * (w * w)) ↔ (U * U * q ≤ 4 * ((D * w) * (D * w))) := by
    have h1 : U * U * (1048576 * q) = 1048576 * (U * U * q) := by grind
    have h2 : 4 * 1048576 * (D * D) * (w * w) = 1048576 * (4 * ((D * w) * (D * w))) := by grind
    rw [h1, h2]; omega
  have k : (U * U * q ≤ 4 * ((D * w) * (D * w))) ↔ (0 ≤ q → U.natAbs * U.natAbs * q.natAbs ≤ 4 * (D.natAbs * w.natAbs * (D.natAbs * w.natAbs))) := by
    have a1 : ((U.natAbs * U.natAbs : Nat) : Int) = U * U := Int.natAbs_mul_self
    have a2 : ((D.natAbs * w.natAbs * (D.natAbs * w.natAbs) : Nat) : Int) = D * w * (D * w) := by rw [← Int.natAbs_mul]; exact Int.natAbs_mul_self
    have n1 : 0 ≤ U * U := by rw [← a1]; exact Int.natCast_nonneg _
    have n2 : 0 ≤ D * w * (D * w) := by rw [← a2]; exact Int.natCast_nonneg _
    by_cases h : 0 ≤ q
    · have a3 : ((U.natAbs * U.natAbs * q.natAbs : Nat) : Int) = U * U * q := by rw [Int.natCast_mul, a1, Int.natAbs_of_nonneg h]
      constructor
      · intro H _; have : ((U.natAbs * U.natAbs * q.natAbs : Nat) : Int) ≤ ((4 * (D.natAbs * w.natAbs * (D.natAbs * w.natAbs)) : Nat) : Int) := by
          rw [a3, Int.natCast_mul, a2]; exact H
        exact Int.ofNat_le.1 this
      · intro H; have := Int.ofNat_le.2 (H h); rw [a3, Int.natCast_mul, a2] at this; exact this
    · have : U * U * q ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos n1 (by omega)
      exact ⟨fun _ h' => absurd h' h, fun _ => by omega⟩
  unfold vOK vOK0
  simp only [e, k]
  by_cases h : 0 ≤ q <;> simp [h]

def Fs.xF (N K : Nat) (T : Int) (F : Fs) : Fx :=
  let r := tab N (sm N K F.rs)
  ⟨tab N (sm N K F.m0), tab N (sm N K F.m1), r, tab N fun J => gi F.dl ((J + (N - 1)) % N) + gi F.dl ((J + (K - 1)) % N) + gi r J,
    tab N fun J => let a := gi F.m0 J; let b := gi F.m1 J
      min (T / 4 + 1) (q40 T a b a b (gi F.dl ((J + (N - 1)) % N) + gi F.dl J + gi F.rs J) / (4 * T) + 1)⟩
theorem x_eq (N K : Nat) (T : Int) (F : Fs) : F.x N K T = F.xF N K T := by
  have e : ∀ q : Int, 1048576 * q / (4 * 1048576 * T) = q / (4 * T) := fun q => by
    rw [show 4 * 1048576 * T = 1048576 * (4 * T) by grind]; exact Int.mul_ediv_mul_of_pos _ _ (by decide)
  simp only [Fs.x, Fs.xF, q4_zero, e]

/-- `formAt` for `t = 0`, one string -/
def formAt0 (n K : Nat) (T U : Int) (X : Fx) (w wt : Array Int) (i : Nat) : Bool :=
  let N := K * n; let D := K * T; let J := K * i
  vOK0 U D (gi w i) (q40 D (gi X.m0 J) (gi X.m1 J) (gi X.m0 J) (gi X.m1 J) (gi X.e J)) &&
  allLt K fun s => let a := (J + s) % N; let b := (J + s + 1) % N; let c := (J + s + K) % N
    vOK0 U D (gi wt i) (q40 D (gi X.m0 a) (gi X.m1 a) (gi X.m0 b) (gi X.m1 b) (max (gi X.e a) (gi X.e b) + gi X.v a + gi X.v c))
theorem formAt_zero (n K : Nat) (T U : Int) (X Y : Fx) (w wt : Array Int) (i : Nat) : formAt n K T U X Y 0 w wt i = formAt0 n K T U X w wt i := by
  simp only [formAt, formAt0, q4_zero, vOK_zero]

def digOKF (n K : Nat) (T U : Int) (F : Fs) (S0 S1 : Array Int) (s : Str) : Bool :=
  let X := F.xF (K * n) K T
  allLt n fun i => digAt n K T U F X S0 S1 s i && formAt0 n K T U X s.w s.wt i
@[csimp] theorem digOK_eqF : @digOK = @digOKF := by
  funext n K T U F S0 S1 s
  simp only [digOK, digOKF, x_eq, formAt_zero]

/-! ## `D + t N`: 64-bit integers, where the numbers are small enough -/
/-- `x` is the number `z`, at most `B` -/
def Is (x : Int64) (z : Int) (B : Nat) : Prop := x.toInt = z ∧ z.natAbs ≤ B
theorem Is.toI {z : Int} {B : Nat} (h : z.natAbs ≤ B) (hB : B ≤ 9223372036854775807) : (Int64.ofInt z).toInt = z := by
  rw [Int64.toInt_ofInt]; exact Int.bmod_eq_of_le (by simp only [Int64.size]; omega) (by simp only [Int64.size]; omega)
theorem Is.of {z : Int} {B : Nat} (h : z.natAbs ≤ B) (hB : B ≤ 9223372036854775807 := by decide) : Is (Int64.ofInt z) z B := ⟨Is.toI h hB, h⟩
theorem Is.ofI (x : Int64) : Int64.ofInt x.toInt = x := by simp
theorem Is.add {x y : Int64} {a b : Int} {A B : Nat} (h : Is x a A) (k : Is y b B) (hB : A + B ≤ 9223372036854775807 := by decide) : Is (x + y) (a + b) (A + B) := by
  have e : (a + b).natAbs ≤ A + B := by have := h.2; have := k.2; omega
  refine ⟨?_, e⟩
  rw [← Is.ofI x, ← Is.ofI y, h.1, k.1, ← Int64.ofInt_add]; exact Is.toI e hB
theorem Is.sub {x y : Int64} {a b : Int} {A B : Nat} (h : Is x a A) (k : Is y b B) (hB : A + B ≤ 9223372036854775807 := by decide) : Is (x - y) (a - b) (A + B) := by
  have e : (a - b).natAbs ≤ A + B := by have := h.2; have := k.2; omega
  refine ⟨?_, e⟩
  rw [← Is.ofI x, ← Is.ofI y, h.1, k.1, ← Int64.ofInt_sub]; exact Is.toI e hB
theorem Is.mul {x y : Int64} {a b : Int} {A B : Nat} (h : Is x a A) (k : Is y b B) (hB : A * B ≤ 9223372036854775807 := by decide) : Is (x * y) (a * b) (A * B) := by
  have e : (a * b).natAbs ≤ A * B := by rw [Int.natAbs_mul]; exact Nat.mul_le_mul h.2 k.2
  refine ⟨?_, e⟩
  rw [← Is.ofI x, ← Is.ofI y, h.1, k.1, ← Int64.ofInt_mul]; exact Is.toI e hB
@[inline] def mx (x y : Int64) : Int64 := if x < y then y else x
@[inline] def mn (x y : Int64) : Int64 := if x < y then x else y
@[inline] def ab (x : Int64) : Int64 := if x < 0 then 0 - x else x
theorem Is.mx {x y : Int64} {a b : Int} {A : Nat} (h : Is x a A) (k : Is y b A) : Is (mx x y) (max a b) A := by
  obtain ⟨h1, h2⟩ := h; obtain ⟨k1, k2⟩ := k
  unfold Pr.mx; split <;> rename_i t <;> rw [Int64.lt_iff_toInt_lt, h1, k1] at t
  · exact ⟨by rw [k1]; omega, by omega⟩
  · exact ⟨by rw [h1]; omega, by omega⟩
theorem Is.mn {x y : Int64} {a b : Int} {A : Nat} (h : Is x a A) (k : Is y b A) : Is (mn x y) (min a b) A := by
  obtain ⟨h1, h2⟩ := h; obtain ⟨k1, k2⟩ := k
  unfold Pr.mn; split <;> rename_i t <;> rw [Int64.lt_iff_toInt_lt, h1, k1] at t
  · exact ⟨by rw [h1]; omega, by omega⟩
  · exact ⟨by rw [k1]; omega, by omega⟩
theorem Is.zero : Is 0 0 0 := ⟨rfl, by decide⟩
theorem Is.ab {x : Int64} {a : Int} {A : Nat} (h : Is x a A) (hA : 0 + A ≤ 9223372036854775807 := by decide) : Is (ab x) (iabs a) A := by
  have k := Is.zero.sub h hA
  obtain ⟨h1, h2⟩ := h
  have e0 : (0 : Int64).toInt = 0 := rfl
  unfold Pr.ab iabs; split <;> rename_i t <;> rw [Int64.lt_iff_toInt_lt, h1, e0] at t
  · exact ⟨by rw [k.1]; omega, by omega⟩
  · exact ⟨by rw [h1]; omega, by omega⟩
/-- `q4` -/
@[inline] def q4W (D tn d1 d2 d3 d4 e1 e2 e3 e4 ed ee : Int64) : Int64 :=
  let z1 := 1024 * d1 + tn * e1; let z2 := 1024 * d2 + tn * e2; let z3 := 1024 * d3 + tn * e3; let z4 := 1024 * d4 + tn * e4; let t2 := tn * tn
  let f1 := D * (1048576 * d1 + t2 * e1) - z1 * z1; let f2 := D * (1048576 * d2 + t2 * e2) - z2 * z2
  let f3 := D * (1048576 * d3 + t2 * e3) - z3 * z3; let f4 := D * (1048576 * d4 + t2 * e4) - z4 * z4
  let hi := mx (mx z1 z2) (mx z3 z4); let lo := mn (mn z1 z2) (mn z3 z4); let D1 := 1024 * D; let D2 := tn * D
  4 * mx (mx f1 f2) (mx f3 f4) + (hi - lo) * (hi - lo) + 4 * (1024 * ed * mx (ab (D1 - 2 * lo)) (ab (D1 - 2 * hi)) + tn * ee * mx (ab (D2 - 2 * lo)) (ab (D2 - 2 * hi)))
theorem q4W_is {D tn d1 d2 d3 d4 e1 e2 e3 e4 ed ee : Int} (hD : D.natAbs ≤ 32768) (ht : tn.natAbs ≤ 4096) (h1 : d1.natAbs ≤ 65536) (h2 : d2.natAbs ≤ 65536) (h3 : d3.natAbs ≤ 65536) (h4 : d4.natAbs ≤ 65536)
    (k1 : e1.natAbs ≤ 65536) (k2 : e2.natAbs ≤ 65536) (k3 : e3.natAbs ≤ 65536) (k4 : e4.natAbs ≤ 65536) (hd : ed.natAbs ≤ 131072) (he : ee.natAbs ≤ 131072) :
    (q4W (.ofInt D) (.ofInt tn) (.ofInt d1) (.ofInt d2) (.ofInt d3) (.ofInt d4) (.ofInt e1) (.ofInt e2) (.ofInt e3) (.ofInt e4) (.ofInt ed) (.ofInt ee)).toInt = q4 D tn d1 d2 d3 d4 e1 e2 e3 e4 ed ee := by
  have D := Is.of hD; have t := Is.of ht; have h1 := Is.of h1; have h2 := Is.of h2; have h3 := Is.of h3; have h4 := Is.of h4
  have k1 := Is.of k1; have k2 := Is.of k2; have k3 := Is.of k3; have k4 := Is.of k4; have hd := Is.of hd; have he := Is.of he
  have c0 : Is 1024 1024 1024 := ⟨rfl, by decide⟩
  have c1 : Is 1048576 1048576 1048576 := ⟨rfl, by decide⟩
  have c2 : Is 2 2 2 := ⟨rfl, by decide⟩
  have c4 : Is 4 4 4 := ⟨rfl, by decide⟩
  have z1 := (c0.mul h1).add (t.mul k1); have z2 := (c0.mul h2).add (t.mul k2); have z3 := (c0.mul h3).add (t.mul k3); have z4 := (c0.mul h4).add (t.mul k4)
  have f1 := (D.mul ((c1.mul h1).add ((t.mul t).mul k1))).sub (z1.mul z1); have f2 := (D.mul ((c1.mul h2).add ((t.mul t).mul k2))).sub (z2.mul z2)
  have f3 := (D.mul ((c1.mul h3).add ((t.mul t).mul k3))).sub (z3.mul z3); have f4 := (D.mul ((c1.mul h4).add ((t.mul t).mul k4))).sub (z4.mul z4)
  have hi := (z1.mx z2).mx (z3.mx z4); have lo := (z1.mn z2).mn (z3.mn z4); have w := hi.sub lo
  have D1 := c0.mul D; have D2 := t.mul D
  have a := (c4.mul ((f1.mx f2).mx (f3.mx f4))).add (w.mul w)
  have b := (((c0.mul hd).mul ((D1.sub (c2.mul lo)).ab.mx (D1.sub (c2.mul hi)).ab)).add ((t.mul he).mul ((D2.sub (c2.mul lo)).ab.mx (D2.sub (c2.mul hi)).ab)))
  exact (a.add (c4.mul b)).1
/-- `vOK` of `q4`, the roots without big numbers if `U` divides `2048 D` -/
@[inline] def sB (B : Nat) (x : Int) : Bool := decide (x.natAbs ≤ B)
def vq (U D tn w d1 d2 d3 d4 e1 e2 e3 e4 ed ee : Int) : Bool :=
  decide (0 ≤ w) && (decide (U ≤ 2 * w) && decide (tn ≤ 1024) ||
    let c := 2048 * D / U
    if (sB 32768 D && sB 4096 tn && sB 65536 d1 && sB 65536 d2 && sB 65536 d3 && sB 65536 d4 && sB 65536 e1 && sB 65536 e2 && sB 65536 e3 && sB 65536 e4 && sB 131072 ed && sB 131072 ee &&
        decide (0 < U) && decide (U * c = 2048 * D) && sB 1073741824 (c * w)) = true then
      let v := Int64.ofInt (c * w)
      decide (q4W (.ofInt D) (.ofInt tn) (.ofInt d1) (.ofInt d2) (.ofInt d3) (.ofInt d4) (.ofInt e1) (.ofInt e2) (.ofInt e3) (.ofInt e4) (.ofInt ed) (.ofInt ee) ≤ v * v)
    else decide (U * U * q4 D tn d1 d2 d3 d4 e1 e2 e3 e4 ed ee ≤ 4 * 1048576 * (D * D) * (w * w)))
theorem vq_step {U D w c Q : Int} {x y : Int64} (u : 0 < U) (h : U * c = 2048 * D) (q : x.toInt = Q) (s : y.toInt = c * w * (c * w)) :
    decide (U * U * Q ≤ 4 * 1048576 * (D * D) * (w * w)) = decide (x ≤ y) := by
  refine decide_eq_decide.2 ?_
  rw [Int64.le_iff_toInt_le, q, s]
  have e : 4 * 1048576 * (D * D) * (w * w) = U * U * (c * w * (c * w)) := by
    have : 4 * 1048576 * (D * D) = (U * c) * (U * c) := by rw [h]; grind
    rw [this]; grind
  rw [e]
  exact ⟨fun h => Int.le_of_mul_le_mul_left h (Int.mul_pos u u), fun h => Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt (Int.mul_pos u u))⟩
theorem vq_eq (U D tn w d1 d2 d3 d4 e1 e2 e3 e4 ed ee : Int) : vOK U D tn w (q4 D tn d1 d2 d3 d4 e1 e2 e3 e4 ed ee) = vq U D tn w d1 d2 d3 d4 e1 e2 e3 e4 ed ee := by
  unfold vOK vq
  refine congrArg _ (congrArg _ ?_)
  dsimp only
  split
  case isFalse => rfl
  case isTrue h =>
  simp only [sB, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, u, c, v⟩ := h
  exact vq_step u c (q4W_is a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12) ((Is.of v).mul (Is.of v)).1
def formAtF (n K : Nat) (T U : Int) (X Y : Fx) (tn : Int) (w wt : Array Int) (i : Nat) : Bool :=
  let N := K * n; let D := K * T; let J := K * i; let x0 := gi X.m0 J; let x1 := gi X.m1 J; let y0 := gi Y.m0 J; let y1 := gi Y.m1 J
  vq U D tn (gi w i) x0 x1 x0 x1 y0 y1 y0 y1 (gi X.e J) (gi Y.e J) &&
  let z := gi wt i
  allLt K fun s => let a := (J + s) % N; let b := (J + s + 1) % N; let c := (J + s + K) % N
    vq U D tn z (gi X.m0 a) (gi X.m1 a) (gi X.m0 b) (gi X.m1 b) (gi Y.m0 a) (gi Y.m1 a) (gi Y.m0 b) (gi Y.m1 b)
      (max (gi X.e a) (gi X.e b) + gi X.v a + gi X.v c) (max (gi Y.e a) (gi Y.e b) + gi Y.v a + gi Y.v c)
def formOKF (n K : Nat) (T U : Int) (FD FN : Fs) (tn : Nat) (s : Str) : Bool :=
  let X := FD.xF (K * n) K T; let Y := FN.xF (K * n) K T
  allLt n (formAtF n K T U X Y tn s.w s.wt)
@[csimp] theorem formOK_eqF : @formOK = @formOKF := by
  funext n K T U FD FN tn s
  have e : ∀ X Y : Fx, formAt n K T U X Y tn s.w s.wt = formAtF n K T U X Y tn s.w s.wt := fun X Y => by
    funext i; simp only [formAt, formAtF, vq_eq]
  simp only [formOK, formOKF, x_eq, e]
end SigmaFifteen.Pr
