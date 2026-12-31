import Solutions.Sigma15.PrSum
import Solutions.Sigma15.PrCell
import Solutions.Sigma15.NumGrid
/-!
# The compiled checker for pairs: from the tables to the pair term
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Pr
open MeasureTheory SigmaFourteen Finset Tile Num

/-- an array as a periodic string, unit `1 / U` -/
def re (n U : ℕ) (a : Array ℤ) (i : ℤ) : ℝ := (gi a (i % n).toNat : ℝ) / U
/-- the strings as real numbers -/
def Str.re (n U : ℕ) (s : Str) : St2 where
  m0 := Pr.re n U s.m0
  m1 := Pr.re n U s.m1
  dl := Pr.re n U s.dl
  rs := Pr.re n U s.rs
  up := Pr.re n U s.up
  st := Pr.re n U s.st
  ec := Pr.re n U s.ec
  eh := Pr.re n U s.eh
  u := Pr.re n U s.u
  g := Pr.re n U s.g
  w := Pr.re n U s.w
  wt := Pr.re n U s.wt

/-! ### Correlations -/
/-- the place of `k` in an array -/
def pl (n : ℕ) (k : ℤ) : ℕ := (k % n).toNat
theorem pl_lt {n : ℕ} (hn : 0 < n) (k : ℤ) : pl n k < n := by
  have h1 := Int.emod_lt_of_pos k (show (0 : ℤ) < n by omega); have h2 := Int.emod_nonneg k (show (n : ℤ) ≠ 0 by omega); unfold pl; omega
theorem pl_cast {n : ℕ} (hn : 0 < n) (k : ℤ) : ((pl n k : ℕ) : ℤ) = k % n := Int.toNat_of_nonneg (Int.emod_nonneg k (by omega))
theorem pl_eq {n : ℕ} (hn : 0 < n) {k : ℤ} {m : ℕ} (h : (m : ℤ) % n = k % n) : m % n = pl n k := by have := pl_cast hn k; zify; rw [this, h]
theorem pl_neg {n : ℕ} (hn : 0 < n) (k : ℤ) : (n - pl n k) % n = pl n (-k) := pl_eq hn (by
  rw [Nat.cast_sub (pl_lt hn k).le, pl_cast hn, show (n : ℤ) - k % n = -(k % n) + n by ring, Int.add_emod_right]
  exact Int.ModEq.neg (Int.mod_modEq k n))
theorem pl_sub {n : ℕ} (hn : 0 < n) (k : ℤ) : (pl n k + (n - 1)) % n = pl n (k - 1) := pl_eq hn (by
  rw [Nat.cast_add, pl_cast hn, Nat.cast_sub hn, show k % (n : ℤ) + ((n : ℤ) - ((1 : ℕ) : ℤ)) = k % n - 1 + n by push_cast; ring, Int.add_emod_right, Int.emod_sub_emod])
theorem pl_neg1 {n : ℕ} (hn : 0 < n) (k : ℤ) : n - 1 - pl n k = pl n (-k - 1) := by
  have h := pl_lt hn k
  rw [← Nat.mod_eq_of_lt (show n - 1 - pl n k < n by omega)]
  refine pl_eq hn ?_
  rw [show ((n - 1 - pl n k : ℕ) : ℤ) = n + (-1 - k % n) by rw [← pl_cast hn k]; omega, Int.add_emod_left, show -k - 1 = -1 - k by ring, Int.sub_emod_emod]
theorem re_nat {n U : ℕ} (a : Array ℤ) {i : ℕ} (hi : i < n) : re n U a i = (gi a i : ℝ) / U := by
  unfold re; rw [Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
theorem corr_dcor {n U : ℕ} (hn : 0 < n) (hU : 0 < U) (x y : Array ℤ) (k : ℤ) : ((corr n (gi x) (gi y) (pl n k) : ℤ) : ℝ) = n * U ^ 2 * dcor n (re n U x) (re n U y) k := by
  have h1 : (n : ℝ) ≠ 0 := by positivity
  have h2 : (U : ℝ) ≠ 0 := by positivity
  unfold dcor corr
  rw [mul_div_assoc', eq_div_iff h1, Int.cast_sum, sum_mul, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi := mem_range.1 hi
  rw [re_nat x hi]
  have : (i + pl n k) % n = ((i + k) % (n : ℤ)).toNat := pl_eq hn (by rw [Nat.cast_add, pl_cast hn, Int.add_emod_emod])
  unfold re
  rw [this, Int.cast_mul]; field_simp

/-! ### One job in real numbers -/
/-- products of a string `X` with `Y` and `Z` -/
def jobR (n : ℕ) (X Y Z : St2) (c1 v1 c2 v2 : ℝ) (p p' : ℝ) (k : ℤ) (g : ℝ) : ℝ :=
  prod2 n X Y c1 p p' k g + v1 * dcor n X.w Y.wt k + (prod2 n X Z c2 p p' k g + v2 * dcor n X.w Z.wt k)

theorem dcor_lin {n : ℕ} (x y z w : ℤ → ℝ) (a b : ℝ) (h : ∀ i, w i = a * y i + b * z i) (k : ℤ) : dcor n x w k = a * dcor n x y k + b * dcor n x z k := by
  unfold dcor
  rw [mul_div_assoc', mul_div_assoc', ← add_div, mul_sum, mul_sum, ← sum_add_distrib]
  congr 1; exact sum_congr rfl fun i _ => by rw [h]; ring
theorem re_tab {n U : ℕ} (hn : 0 < n) (f : ℕ → ℤ) (i : ℤ) : re n U (tab n f) i = (f (pl n i) : ℝ) / U := by
  show (((tab n f).getD (pl n i) 0 : ℤ) : ℝ) / U = _
  rw [tab_lt _ _ (pl_lt hn i)]
theorem re_succ {n U : ℕ} (hn : 0 < n) (a : Array ℤ) (i : ℤ) : (gi a ((pl n i + 1) % n) : ℝ) / U = re n U a (i + 1) := by
  have : (pl n i + 1) % n = pl n (i + 1) := pl_eq hn (by push_cast; rw [pl_cast hn, Int.emod_add_emod])
  rw [this]; rfl

/-- node quantity of a job, second distance at the end `b` -/
def nodeR (n : ℕ) (X Y Z : St2) (m : St2 → ℤ → ℝ) (m' : St2 → ℤ → ℝ) (c1 c2 : ℝ) (k : ℤ) : ℝ :=
  -(c1 * dcor n (m X) (m' Y) k + c2 * dcor n (m X) (m' Z) k) + |c1| * lin2 n X Y k + |c2| * lin2 n X Z k
def cellR (n : ℕ) (X Y Z : St2) (m : St2 → ℤ → ℝ) (c1 v1 c2 v2 : ℝ) (k : ℤ) : ℝ :=
  -(c1 * dcor n (m X) (dec' Y) k + c2 * dcor n (m X) (dec' Z) k) + |c1| * turn2 n X Y k + |c2| * turn2 n X Z k + v1 * dcor n X.w Y.wt k + v2 * dcor n X.w Z.wt k

theorem jobR_eq (n : ℕ) (X Y Z : St2) (c1 v1 c2 v2 p p' : ℝ) (k : ℤ) (g : ℝ) : jobR n X Y Z c1 v1 c2 v2 p p' k g =
    (1 - p) * (1 - p') * ((1 - g) * nodeR n X Y Z St2.m0 St2.m0 c1 c2 k + g * nodeR n X Y Z St2.m0 St2.m0 c1 c2 (k + 1) + cellR n X Y Z St2.m0 c1 v1 c2 v2 k) +
    (1 - p) * p' * ((1 - g) * nodeR n X Y Z St2.m0 St2.m1 c1 c2 k + g * nodeR n X Y Z St2.m0 St2.m1 c1 c2 (k + 1) + cellR n X Y Z St2.m0 c1 v1 c2 v2 k) +
    p * (1 - p') * ((1 - g) * nodeR n X Y Z St2.m1 St2.m0 c1 c2 k + g * nodeR n X Y Z St2.m1 St2.m0 c1 c2 (k + 1) + cellR n X Y Z St2.m1 c1 v1 c2 v2 k) +
    p * p' * ((1 - g) * nodeR n X Y Z St2.m1 St2.m1 c1 c2 k + g * nodeR n X Y Z St2.m1 St2.m1 c1 c2 (k + 1) + cellR n X Y Z St2.m1 c1 v1 c2 v2 k) := by
  unfold jobR prod2 nodeR cellR ang main2 mid2; ring

section ints
variable {n U : ℕ} (hn : 0 < n) (hU : 0 < U) (j : Job) (x Y Z : Str)
include hn hU
theorem nodeI_eq {m : Str → Array ℤ} {M : St2 → ℤ → ℝ} (hm : re n U (m x) = M (x.re n U)) {yb : Mix → Array ℤ} {m' : Str → Array ℤ} {M' : St2 → ℤ → ℝ} (hy : ∀ s : Str, re n U (m' s) = M' (s.re n U))
    (hb : yb (mix n j Y Z) = tab n fun i => -(j.c1 * gi (m' Y) i + j.c2 * gi (m' Z) i)) (k : ℤ) :
    (nodeI n (m x) x (yb (mix n j Y Z)) (mix n j Y Z) (pl n k) : ℝ) = n * U ^ 2 * nodeR n (x.re n U) (Y.re n U) (Z.re n U) M M' j.c1 j.c2 k := by
  have a : ∀ c : ℤ, ((iabs c : ℤ) : ℝ) = |(c : ℝ)| := fun c => by unfold iabs; rw [Int.natCast_natAbs, Int.cast_abs]
  have L : ∀ (q : Array ℤ) (f1 f2 : Str → Array ℤ), dcor n (re n U q) (re n U (tab n fun i => iabs j.c1 * gi (f1 Y) i + iabs j.c2 * gi (f2 Z) i)) k =
      |(j.c1 : ℝ)| * dcor n (re n U q) (re n U (f1 Y)) k + |(j.c2 : ℝ)| * dcor n (re n U q) (re n U (f2 Z)) k := fun q f1 f2 =>
    dcor_lin _ _ _ _ _ _ (fun i => by rw [re_tab hn]; push_cast; rw [a, a]; unfold re pl; ring) k
  unfold nodeI
  push_cast
  simp only [corr_dcor hn hU, hb]
  rw [dcor_lin (re n U (m x)) (re n U (m' Y)) (re n U (m' Z)) _ (-(j.c1 : ℝ)) (-(j.c2 : ℝ)) (fun i => by rw [re_tab hn]; push_cast; unfold re pl; ring) k]
  simp only [mix]
  rw [L _ Str.g Str.g, L _ Str.dl Str.dl, L _ Str.u Str.u, L _ Str.rs Str.rs, hm, hy, hy]
  unfold nodeR lin2
  simp only [Str.re]; ring
theorem cellI_eq {m : Str → Array ℤ} {M : St2 → ℤ → ℝ} (hm : re n U (m x) = M (x.re n U)) (k : ℤ) :
    (cellI n (m x) x (mix n j Y Z) (pl n k) : ℝ) = n * U ^ 2 * cellR n (x.re n U) (Y.re n U) (Z.re n U) M j.c1 j.v1 j.c2 j.v2 k := by
  have a : ∀ c : ℤ, ((iabs c : ℤ) : ℝ) = |(c : ℝ)| := fun c => by unfold iabs; rw [Int.natCast_natAbs, Int.cast_abs]
  unfold cellI
  push_cast
  simp only [corr_dcor hn hU, mix]
  rw [dcor_lin (re n U (m x)) (dec' (Y.re n U)) (dec' (Z.re n U)) _ (-(j.c1 : ℝ)) (-(j.c2 : ℝ)) (fun i => by
      rw [re_tab hn]; push_cast; simp only [dec', Str.re]; rw [← re_succ hn, ← re_succ hn]; unfold re pl; ring) k,
    dcor_lin (re n U x.st) (fun i => (Y.re n U).eh (i + 1)) (fun i => (Z.re n U).eh (i + 1)) _ |(j.c1 : ℝ)| |(j.c2 : ℝ)| (fun i => by
      rw [re_tab hn]; push_cast; simp only [Str.re]; rw [a, a, ← re_succ hn, ← re_succ hn]; ring) k,
    dcor_lin (re n U x.w) (re n U Y.wt) (re n U Z.wt) _ (j.v1 : ℝ) (j.v2 : ℝ) (fun i => by rw [re_tab hn]; push_cast; unfold re pl; ring) k, hm]
  unfold cellR turn2
  simp only [Str.re]; ring
end ints

/-- a table as a function of the angle -/
def tbR (n U : ℕ) (T : Array ℤ) (k : ℤ) : ℝ := (gi T (pl n k) : ℝ) / (n * U ^ 2)

/-- the four tables of a pair of cells -/
def tabs (P : Plan) (o : ℤ) (J : List Job) (S S' : Array Str) : Array ℤ × Array ℤ × Array ℤ × Array ℤ := pairT P cvA o (xcell P J S) (ycell P J S')

theorem foldl_max {α : Type*} (f : α → ℤ) : ∀ (L : List α) (m : ℤ), m ≤ L.foldl (fun m x => max m (f x)) m ∧ ∀ x ∈ L, f x ≤ L.foldl (fun m x => max m (f x)) m
  | [], m => ⟨le_rfl, by simp⟩
  | x :: L, m => by
    obtain ⟨h1, h2⟩ := foldl_max f L (max m (f x))
    refine ⟨(le_max_left _ _).trans h1, fun y hy => ?_⟩
    rcases List.mem_cons.1 hy with rfl | hy
    exacts [(le_max_right _ _).trans h1, h2 y hy]
theorem foldl_add {α : Type*} (f : α → ℤ) : ∀ (L : List α) (m : ℤ), L.foldl (fun m x => m + f x) m = m + (L.map f).sum
  | [], m => by simp
  | x :: L, m => by rw [List.foldl_cons, foldl_add f L, List.map_cons, List.sum_cons, add_assoc]

theorem rangeOK_ok {P : Plan} {X : XCell} {Y : YCell} (h : rangeOK P X Y = true) : 2 * (((2 ^ P.k : ℕ) : ℤ) * (X.b * Y.b)) < 11240984676627644417 := by
  rw [rangeOK, decide_eq_true_eq] at h
  push_cast at h ⊢
  generalize (2 : ℤ) ^ P.k * (X.b * Y.b) = z at h ⊢
  omega
theorem cast_list {α : Type*} (f : α → ℤ) (L : List α) : (((L.map f).sum : ℤ) : ℝ) = (L.map fun x => (f x : ℝ)).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih]
/-- **All jobs of a pair of cells against its tables.** -/
theorem tabs_ok {P : Plan} (hP : P.ok = true) (o : ℤ) (J : List Job) (S S' : Array Str) (hr : rangeOK P (xcell P J S) (ycell P J S') = true) {U : ℕ} (hU : 0 < U)
    {p p' g : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hp' : p' ∈ Set.Icc (0 : ℝ) 1) (hg : g ∈ Set.Icc (0 : ℝ) 1) (k : ℤ) :
    let n := 2 ^ P.k; let T := tabs P o J S S'
    let F := fun (j : Job) (k : ℤ) (g : ℝ) => jobR n ((nthS S j.x).re n U) ((nthS S' j.y1).re n U) ((nthS S' j.y2).re n U) j.c1 j.v1 j.c2 j.v2 p p' k g
    (J.map fun j => F j k g + F j (-k - 1) (1 - g)).sum + o / (n * U ^ 2) ≤
      (1 - p) * (1 - p') * ang (tbR n U T.1) k g + (1 - p) * p' * ang (tbR n U T.2.1) k g + p * (1 - p') * ang (tbR n U T.2.2.1) k g + p * p' * ang (tbR n U T.2.2.2) k g := by
  intro n T F
  have hn : 0 < n := by positivity
  have hD : (0 : ℝ) < n * U ^ 2 := by positivity
  let L : List (Str × Mix) := J.map fun j => (nthS S j.x, mix n j (nthS S' j.y1) (nthS S' j.y2))
  have hb := foldl_max (fun j : Job => (nthS S j.x).sup n) J 0
  have hsum : (ycell P J S').b = (L.map fun x => x.2.sup n).sum := by
    simp only [ycell, foldl_add, zero_add, L, List.map_map, Function.comp_def]; rfl
  have M := pairT_ok (Plan.ok_ok hP) o L (bX := (xcell P J S).b) (bY := (ycell P J S').b) (by
      intro x hx; obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx; exact hb.2 j hj) hsum.ge hb.1 (rangeOK_ok hr)
  have eT : pairT P cvA o ⟨L.map fun x => x.1.xs P, (xcell P J S).b⟩ ⟨L.map fun x => x.2.ys' P, (ycell P J S').b⟩ = T := by
    simp only [T, tabs, xcell, ycell, L, List.map_map, Function.comp_def, n]
  simp only [eT] at M
  -- one corner
  have key : ∀ (Tq : Array ℤ) (m : Str → Array ℤ) (yb : Mix → Array ℤ) (Mx My : St2 → ℤ → ℝ) (m' : Str → Array ℤ), (∀ s : Str, re n U (m s) = Mx (s.re n U)) → (∀ s : Str, re n U (m' s) = My (s.re n U)) →
      (∀ j Y Z, yb (mix n j Y Z) = tab n fun i => -(j.c1 * gi (m' Y) i + j.c2 * gi (m' Z) i)) →
      (∀ k < n, gi Tq k = (L.map fun x => nodeI n (m x.1) x.1 (yb x.2) x.2 k).sum + (L.map fun x => nodeI n (m x.1) x.1 (yb x.2) x.2 ((n - k) % n)).sum +
        max ((L.map fun x => cellI n (m x.1) x.1 x.2 k).sum + (L.map fun x => cellI n (m x.1) x.1 x.2 (n - 1 - k)).sum)
          ((L.map fun x => cellI n (m x.1) x.1 x.2 ((k + (n - 1)) % n)).sum + (L.map fun x => cellI n (m x.1) x.1 x.2 (n - 1 - (k + (n - 1)) % n)).sum) + o) →
      let N := fun k => (J.map fun j => nodeR n ((nthS S j.x).re n U) ((nthS S' j.y1).re n U) ((nthS S' j.y2).re n U) Mx My j.c1 j.c2 k).sum
      let C := fun k => (J.map fun j => cellR n ((nthS S j.x).re n U) ((nthS S' j.y1).re n U) ((nthS S' j.y2).re n U) Mx j.c1 j.v1 j.c2 j.v2 k).sum
      ((1 - g) * N k + g * N (k + 1) + C k) + ((1 - (1 - g)) * N (-k - 1) + (1 - g) * N (-k - 1 + 1) + C (-k - 1)) + o / (n * U ^ 2) ≤ ang (tbR n U Tq) k g := by
    intro Tq m yb Mx My m' hm hm' hyb hT N C
    have cs := fun f => cast_list f J
    have eN : ∀ k : ℤ, (((L.map fun x => nodeI n (m x.1) x.1 (yb x.2) x.2 (pl n k)).sum : ℤ) : ℝ) = n * U ^ 2 * N k := fun k => by
      simp only [L, List.map_map, Function.comp_def, N]
      rw [cs, ← List.sum_map_mul_left]
      congr 1; exact List.map_congr_left fun j _ => nodeI_eq hn hU j _ _ _ (hm _) (fun s => hm' s) (hyb _ _ _) k
    have eC : ∀ k : ℤ, (((L.map fun x => cellI n (m x.1) x.1 x.2 (pl n k)).sum : ℤ) : ℝ) = n * U ^ 2 * C k := fun k => by
      simp only [L, List.map_map, Function.comp_def, C]
      rw [cs, ← List.sum_map_mul_left]
      congr 1; exact List.map_congr_left fun j _ => cellI_eq hn hU j _ _ _ (hm _) k
    have t : ∀ k : ℤ, tbR n U Tq k = N k + N (-k) + max (C k + C (-k - 1)) (C (k - 1) + C (-k)) + o / (n * U ^ 2) := fun k => by
      unfold tbR
      rw [hT _ (pl_lt hn k), pl_neg hn, pl_sub hn, pl_neg1 hn, pl_neg1 hn, show -(k - 1) - 1 = -k by ring]
      simp only [Int.cast_add, Int.cast_max]
      rw [eN, eN, eC, eC, eC, eC, ← mul_add, ← mul_add, ← mul_add, ← mul_max_of_nonneg _ _ hD.le]
      field_simp
    unfold ang
    rw [t, t]
    have m1 := mul_le_mul_of_nonneg_left (le_max_left (C k + C (-k - 1)) (C (k - 1) + C (-k))) (show 0 ≤ 1 - g by linarith [hg.2])
    have m2 := mul_le_mul_of_nonneg_left (le_max_right (C (k + 1) + C (-(k + 1) - 1)) (C (k + 1 - 1) + C (-(k + 1)))) hg.1
    rw [show -k - 1 + 1 = -k by ring]
    rw [show k + 1 - 1 = k by ring, show -(k + 1) = -k - 1 by ring] at m2 ⊢
    linarith
  have k00 := key T.1 Str.m0 Mix.y0 St2.m0 St2.m0 Str.m0 (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl) fun k hk => (M k hk).1
  have k01 := key T.2.1 Str.m0 Mix.y1 St2.m0 St2.m1 Str.m1 (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl) fun k hk => (M k hk).2.1
  have k10 := key T.2.2.1 Str.m1 Mix.y0 St2.m1 St2.m0 Str.m0 (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl) fun k hk => (M k hk).2.2.1
  have k11 := key T.2.2.2 Str.m1 Mix.y1 St2.m1 St2.m1 Str.m1 (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl) fun k hk => (M k hk).2.2.2
  obtain ⟨p0, p1⟩ := hp
  obtain ⟨q0, q1⟩ := hp'
  have p1' := sub_nonneg.2 p1; have q1' := sub_nonneg.2 q1
  refine le_trans (le_of_eq ?_) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left k00 (mul_nonneg p1' q1')) (mul_le_mul_of_nonneg_left k01 (mul_nonneg p1' q0)))
    (mul_le_mul_of_nonneg_left k10 (mul_nonneg p0 q1'))) (mul_le_mul_of_nonneg_left k11 (mul_nonneg p0 q0)))
  have hF : (J.map fun j => F j k g + F j (-k - 1) (1 - g)).sum = (J.map fun j => F j k g).sum + (J.map fun j => F j (-k - 1) (1 - g)).sum := List.sum_map_add
  rw [hF]
  simp only [F, jobR_eq, List.sum_map_add, List.sum_map_mul_left]
  ring
end SigmaFifteen.Pr
