import Solutions.Sigma15.PrNtt
/-!
# The compiled checker for pairs: the tables are the sums of correlations, as integers
-/
set_option autoImplicit false
namespace SigmaFifteen.Pr
open Finset

/-- `s` is the transform of `D 0, …, D (n - 1)` -/
structure Rep (P : Plan) (s : Sp) (D : ℕ → ℤ) : Prop where
  ra : Rd pA s.a
  rb : Rd pB s.b
  a : ∀ j < 2 ^ P.k, vz pA s.a j = ∑ t ∈ range (2 ^ P.k), (D t : ZMod pA) * rt (vz pA P.zA) P.k j ^ t
  b : ∀ j < 2 ^ P.k, vz pB s.b j = ∑ t ∈ range (2 ^ P.k), (D t : ZMod pB) * rt (vz pB P.zB) P.k j ^ t

structure PlanOK (P : Plan) : Prop where
  a : twOK pA (2 ^ P.k / 2) P.zA P.yA = true
  b : twOK pB (2 ^ P.k / 2) P.zB P.yB = true
  na : P.niA.toNat * 2 ^ P.k % pA = 1
  nb : P.niB.toNat * 2 ^ P.k % pB = 1
  la : P.niA.toNat < 2 ^ 32
  lb : P.niB.toNat < 2 ^ 32
theorem Plan.ok_ok {P : Plan} (h : P.ok = true) : PlanOK P := by
  simp only [Plan.ok, Bool.and_eq_true, Nat.beq_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨h1, h2, h3, h4, UInt64.lt_iff_toNat_lt.1 h5, UInt64.lt_iff_toNat_lt.1 h6⟩

variable {P : Plan}
theorem Rep.congr {s : Sp} {D E : ℕ → ℤ} (h : Rep P s D) (e : ∀ i < 2 ^ P.k, D i = E i) : Rep P s E :=
  ⟨h.ra, h.rb, fun j hj => (h.a j hj).trans (sum_congr rfl fun t ht => by rw [e t (mem_range.1 ht)]), fun j hj => (h.b j hj).trans (sum_congr rfl fun t ht => by rw [e t (mem_range.1 ht)])⟩

theorem spec_ok (hP : PlanOK P) (f : ℕ → ℤ) : Rep P (spec P f) f := by
  have key : ∀ {p : ℕ} (_ : 0 < p) (_ : p < 2 ^ 32), Rd p (tab (2 ^ P.k) fun i => resid p (f i)) ∧ ∀ i < 2 ^ P.k, vz p (tab (2 ^ P.k) fun i => resid p (f i)) i = f i := fun h0 h1 =>
    ⟨fun i => by rw [tab_getD]; split_ifs; exacts [(resid_ok h0 h1 _).1, h0], fun i hi => by unfold vz; rw [tab_lt _ _ hi]; exact (resid_ok h0 h1 _).2⟩
  have kA := key (p := pA) (by decide) (by decide); have kB := key (p := pB) (by decide) (by decide)
  obtain ⟨a1, a2⟩ := fwd_eval redA_ok hP.a kA.1
  obtain ⟨b1, b2⟩ := fwd_eval redB_ok hP.b kB.1
  exact ⟨a1, b1, fun j hj => (a2 j hj).trans (sum_congr rfl fun t ht => by rw [kA.2 t (mem_range.1 ht)]), fun j hj => (b2 j hj).trans (sum_congr rfl fun t ht => by rw [kB.2 t (mem_range.1 ht)])⟩

section arr
variable {red : UInt64 → UInt32} {Q : UInt64} {p : ℕ}
theorem Red.lt' (h : Red red Q p) (x : UInt64) : (red x).toNat < p := by rw [h.red]; exact Nat.mod_lt _ h.pos
theorem tab_rd (h : Red red Q p) (n : ℕ) (f : ℕ → UInt64) : Rd p (tab n fun i => red (f i)) := fun i => by rw [tab_getD]; split_ifs; exacts [h.lt' _, h.pos]
theorem cast32 (x : UInt32) : x.toUInt64.toNat < 2 ^ 32 := by rw [UInt32.toNat_toUInt64]; exact u32 x
theorem ma_ok (h : Red red Q p) {n : ℕ} (t x y : Array UInt32) : Rd p (ma red n t x y) ∧ ∀ i < n, vz p (ma red n t x y) i = vz p t i + vz p x i * vz p y i :=
  ⟨tab_rd h _ _, fun i hi => by unfold ma vz; rw [tab_lt _ _ hi, h.mac _ _ _ (at_lt _ _) (at_lt _ _) (at_lt _ _)]; simp only [at_nat]⟩
theorem ma2_ok (h : Red red Q p) {n : ℕ} (t x y x1 y1 : Array UInt32) : Rd p (ma2 red n t x y x1 y1) ∧
    ∀ i < n, vz p (ma2 red n t x y x1 y1) i = vz p t i + vz p x i * vz p y i + vz p x1 i * vz p y1 i :=
  ⟨tab_rd h _ _, fun i hi => by
    unfold ma2 vz
    rw [tab_lt _ _ hi, h.mac _ _ _ (cast32 _) (at_lt _ _) (at_lt _ _), UInt32.toNat_toUInt64, h.mac _ _ _ (at_lt _ _) (at_lt _ _) (at_lt _ _)]; simp only [at_nat]⟩
theorem ma4_ok (h : Red red Q p) {n : ℕ} (t x y x1 y1 x2 y2 x3 y3 : Array UInt32) : Rd p (ma4 red n t x y x1 y1 x2 y2 x3 y3) ∧
    ∀ i < n, vz p (ma4 red n t x y x1 y1 x2 y2 x3 y3) i = vz p t i + vz p x i * vz p y i + vz p x1 i * vz p y1 i + vz p x2 i * vz p y2 i + vz p x3 i * vz p y3 i :=
  ⟨tab_rd h _ _, fun i hi => by
    unfold ma4 vz
    rw [tab_lt _ _ hi, h.mac _ _ _ (cast32 _) (at_lt _ _) (at_lt _ _), UInt32.toNat_toUInt64, h.mac _ _ _ (cast32 _) (at_lt _ _) (at_lt _ _), UInt32.toNat_toUInt64,
      h.mac _ _ _ (cast32 _) (at_lt _ _) (at_lt _ _), UInt32.toNat_toUInt64, h.mac _ _ _ (at_lt _ _) (at_lt _ _) (at_lt _ _)]
    simp only [at_nat]⟩
theorem hl32 (x : UInt64) : x.toNat = (hi32 x).toNat * 2 ^ 32 + (lo32 x).toNat ∧ (hi32 x).toNat < 2 ^ 32 ∧ (lo32 x).toNat < 2 ^ 32 := by
  have h1 : (hi32 x).toNat = x.toNat / 2 ^ 32 := by unfold hi32; rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; rfl
  have h2 : (lo32 x).toNat = x.toNat % 2 ^ 32 := by unfold lo32; rw [UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 32
  have := UInt64.toNat_lt x
  rw [h1, h2]; omega
theorem redHL_ok (h : Red red Q p) {R a l t : UInt64} (hR : R.toNat < 2 ^ 30) (hR' : (R.toNat : ZMod p) = 2 ^ 32) (hl : l.toNat < 2 ^ 36) (ht : t.toNat < 2 ^ 32) :
    ((redHL red R a l t).toNat : ZMod p) = a.toNat * 2 ^ 32 + l.toNat + t.toNat := by
  have h1 := cast32 (red a)
  have h2 : (red a).toUInt64.toNat * R.toNat ≤ (2 ^ 32 - 1) * (2 ^ 30 - 1) := Nat.mul_le_mul (by omega) (by omega)
  unfold redHL
  rw [h.val, UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_add, Nat.mod_eq_of_lt (show (red a).toUInt64.toNat * R.toNat < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show l.toNat + t.toNat < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (by omega), UInt32.toNat_toUInt64]
  push_cast; rw [hR', h.val]; ring
theorem rx_ok (q : Array UInt32 × Array UInt32) (i : ℕ) : ((rx q i).toNat : ZMod p) = vz p q.1 i * vz p q.2 i := by
  unfold rx vz; rw [mul_nat (at_lt _ _) (at_lt _ _), at_nat, at_nat]; push_cast; rfl
theorem hl_z (x : UInt64) : ((hi32 x).toNat : ZMod p) * 2 ^ 32 + (lo32 x).toNat = x.toNat := by
  conv_rhs => rw [(hl32 x).1]
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
theorem mb8_ok (h : Red red Q p) {R : UInt64} (hR : R.toNat < 2 ^ 30) (hR' : (R.toNat : ZMod p) = 2 ^ 32) {n : ℕ} (t : Array UInt32) (q0 q1 q2 q3 q4 q5 q6 q7 : Array UInt32 × Array UInt32) :
    Rd p (mb8 red R n t q0 q1 q2 q3 q4 q5 q6 q7) ∧ ∀ i < n, vz p (mb8 red R n t q0 q1 q2 q3 q4 q5 q6 q7) i = vz p t i + (vz p q0.1 i * vz p q0.2 i + vz p q1.1 i * vz p q1.2 i + vz p q2.1 i * vz p q2.2 i +
      vz p q3.1 i * vz p q3.2 i + vz p q4.1 i * vz p q4.2 i + vz p q5.1 i * vz p q5.2 i + vz p q6.1 i * vz p q6.2 i + vz p q7.1 i * vz p q7.2 i) :=
  ⟨tab_rd h _ _, fun i hi => by
    conv_lhs => unfold mb8 vz
    rw [tab_lt _ _ hi]; dsimp only
    simp only [← rx_ok (p := p), ← hl_z (p := p) (rx _ i)]
    generalize rx q0 i = a0; generalize rx q1 i = a1; generalize rx q2 i = a2; generalize rx q3 i = a3; generalize rx q4 i = a4; generalize rx q5 i = a5; generalize rx q6 i = a6; generalize rx q7 i = a7
    have b0 := hl32 a0; have b1 := hl32 a1; have b2 := hl32 a2; have b3 := hl32 a3; have b4 := hl32 a4; have b5 := hl32 a5; have b6 := hl32 a6; have b7 := hl32 a7
    have eh : (hi32 a0 + hi32 a1 + hi32 a2 + hi32 a3 + hi32 a4 + hi32 a5 + hi32 a6 + hi32 a7).toNat = (hi32 a0).toNat + (hi32 a1).toNat + (hi32 a2).toNat + (hi32 a3).toNat + (hi32 a4).toNat + (hi32 a5).toNat + (hi32 a6).toNat + (hi32 a7).toNat := by
      simp only [UInt64.toNat_add]; omega
    have el : (lo32 a0 + lo32 a1 + lo32 a2 + lo32 a3 + lo32 a4 + lo32 a5 + lo32 a6 + lo32 a7).toNat = (lo32 a0).toNat + (lo32 a1).toNat + (lo32 a2).toNat + (lo32 a3).toNat + (lo32 a4).toNat + (lo32 a5).toNat + (lo32 a6).toNat + (lo32 a7).toNat := by
      simp only [UInt64.toNat_add]; omega
    rw [redHL_ok h hR hR' (by rw [el]; omega) (at_lt _ _), eh, el, at_nat]; unfold vz; push_cast; ring⟩
theorem mb3_ok (h : Red red Q p) {R : UInt64} (hR : R.toNat < 2 ^ 30) (hR' : (R.toNat : ZMod p) = 2 ^ 32) {n : ℕ} (t : Array UInt32) (q0 q1 q2 : Array UInt32 × Array UInt32) :
    Rd p (mb3 red R n t q0 q1 q2) ∧ ∀ i < n, vz p (mb3 red R n t q0 q1 q2) i = vz p t i + (vz p q0.1 i * vz p q0.2 i + vz p q1.1 i * vz p q1.2 i + vz p q2.1 i * vz p q2.2 i) :=
  ⟨tab_rd h _ _, fun i hi => by
    conv_lhs => unfold mb3 vz
    rw [tab_lt _ _ hi]; dsimp only
    simp only [← rx_ok (p := p), ← hl_z (p := p) (rx _ i)]
    generalize rx q0 i = a0; generalize rx q1 i = a1; generalize rx q2 i = a2
    have b0 := hl32 a0; have b1 := hl32 a1; have b2 := hl32 a2
    have eh : (hi32 a0 + hi32 a1 + hi32 a2).toNat = (hi32 a0).toNat + (hi32 a1).toNat + (hi32 a2).toNat := by simp only [UInt64.toNat_add]; omega
    have el : (lo32 a0 + lo32 a1 + lo32 a2).toNat = (lo32 a0).toNat + (lo32 a1).toNat + (lo32 a2).toNat := by simp only [UInt64.toNat_add]; omega
    rw [redHL_ok h hR hR' (by rw [el]; omega) (at_lt _ _), eh, el, at_nat]; unfold vz; push_cast; ring⟩
theorem psum_ok (h : Red red Q p) {R : UInt64} (hR : R.toNat < 2 ^ 30) (hR' : (R.toNat : ZMod p) = 2 ^ 32) {n : ℕ} (L : List (Array UInt32 × Array UInt32)) (t : Array UInt32) (ht : Rd p t) :
    Rd p (psum red R n L t) ∧ ∀ i < n, vz p (psum red R n L t) i = vz p t i + (L.map fun q => vz p q.1 i * vz p q.2 i).sum := by
  revert ht
  fun_induction psum red R n L t with
  | case1 q0 q1 q2 q3 q4 q5 q6 q7 L t ih =>
    intro _
    obtain ⟨a, b⟩ := mb8_ok h hR hR' (n := n) t q0 q1 q2 q3 q4 q5 q6 q7
    obtain ⟨c, d⟩ := ih a
    exact ⟨c, fun i hi => by rw [d i hi, b i hi]; simp only [List.map_cons, List.sum_cons]; ring⟩
  | case2 q0 q1 q2 L t _ ih =>
    intro _
    obtain ⟨a, b⟩ := mb3_ok h hR hR' (n := n) t q0 q1 q2
    obtain ⟨c, d⟩ := ih a
    exact ⟨c, fun i hi => by rw [d i hi, b i hi]; simp only [List.map_cons, List.sum_cons]; ring⟩
  | case3 q L t _ _ ih =>
    intro _
    obtain ⟨a, b⟩ := ma_ok h (n := n) t q.1 q.2
    obtain ⟨c, d⟩ := ih a
    exact ⟨c, fun i hi => by rw [d i hi, b i hi]; simp only [List.map_cons, List.sum_cons]; ring⟩
  | case4 t => intro ht; exact ⟨ht, fun i _ => by simp⟩
theorem full_sum (i : ℕ) (L : List (Array UInt32 × Array UInt32)) : ((L.filter full).map fun q => vz p q.1 i * vz p q.2 i).sum = (L.map fun q => vz p q.1 i * vz p q.2 i).sum := by
  induction L with
  | nil => rfl
  | cons q L ih =>
    rw [List.filter_cons]; split
    · rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih]
    · next h =>
      have e : ∀ a : Array UInt32, a.isEmpty = true → vz p a i = 0 := fun a ha => by rw [Array.isEmpty_iff.1 ha]; simp [vz]
      have : vz p q.1 i * vz p q.2 i = 0 := by
        simp only [full, Bool.not_eq_true', Bool.not_eq_false, Bool.or_eq_true] at h
        rcases h with h | h
        · rw [e _ h, zero_mul]
        · rw [e _ h, mul_zero]
      rw [List.map_cons, List.sum_cons, ih, this, zero_add]
theorem adU_ok (h : Red red Q p) {n : ℕ} (s t : Array UInt32) : Rd p (adU red n s t) ∧ ∀ i < n, vz p (adU red n s t) i = vz p s i + vz p t i :=
  ⟨tab_rd h _ _, fun i hi => by unfold adU vz; rw [tab_lt _ _ hi, h.add _ _ (at_lt _ _) (at_lt _ _)]; simp only [at_nat]⟩
end arr

/-- the values at the roots of the reversed string times those of the other one -/
theorem corr_z {p K : ℕ} {z y : Array UInt32} (ht : twOK p (2 ^ K / 2) z y = true) (X Y : ℕ → ℤ) {j : ℕ} (hj : j < 2 ^ K) :
    (∑ t ∈ range (2 ^ K), ((X ((2 ^ K - t) % 2 ^ K) : ℤ) : ZMod p) * rt (vz p z) K j ^ t) * ∑ t ∈ range (2 ^ K), (Y t : ZMod p) * rt (vz p z) K j ^ t =
      ∑ t ∈ range (2 ^ K), ((corr (2 ^ K) X Y t : ℤ) : ZMod p) * rt (vz p z) K j ^ t := by
  have := corr_eval (n := 2 ^ K) (by positivity) (rt_pow (twOK_ok ht).2 K le_rfl j hj) (fun i => (X i : ZMod p)) (fun i => (Y i : ZMod p))
  rw [this]
  refine sum_congr rfl fun t _ => ?_
  simp [corr]

/-- transform of the reversed string `X` -/
def RepR (P : Plan) (s : Sp) (X : ℕ → ℤ) : Prop := Rep P s fun i => X ((2 ^ P.k - i) % 2 ^ P.k)
theorem zeroA_ok {a : Array ℤ} (h : zeroA a = true) (i : ℕ) : gi a i = 0 := by
  unfold zeroA at h; rw [Array.all_eq_true] at h
  unfold gi; rw [Array.getD_eq_getD_getElem?]
  by_cases hi : i < a.size
  · rw [Array.getElem?_eq_getElem hi]; exact of_decide_eq_true (h i hi)
  · rw [Array.getElem?_eq_none (by omega)]; rfl
theorem Rep.nil {f : ℕ → ℤ} (h : ∀ i, f i = 0) : Rep P Sp.nil f :=
  ⟨fun _ => show 0 < pA by decide, fun _ => show 0 < pB by decide, fun j _ => by simp [Sp.nil, vz, h], fun j _ => by simp [Sp.nil, vz, h]⟩
theorem specR_ok (hP : PlanOK P) (a : Array ℤ) : RepR P (specR P a) (gi a) := by
  unfold specR; split
  · next h => exact Rep.nil fun i => zeroA_ok h _
  · exact spec_ok hP _
theorem specF_ok (hP : PlanOK P) (a : Array ℤ) : Rep P (specF P a) (gi a) := by
  unfold specF; split
  · next h => exact Rep.nil fun i => zeroA_ok h _
  · exact spec_ok hP _
theorem Rep.zero : Rep P (Sp.zero (2 ^ P.k)) fun _ => 0 := by
  have : ∀ {p : ℕ}, 0 < p → Rd p (tab (2 ^ P.k) fun _ => 0) ∧ ∀ j, vz p (tab (2 ^ P.k) fun _ => 0) j = 0 := fun h => by
    have e : ∀ j, (tab (2 ^ P.k) fun _ => (0 : UInt32)).getD j 0 = 0 := fun j => by rw [tab_getD]; split_ifs <;> rfl
    exact ⟨fun j => by rw [e]; exact h, fun j => by unfold vz; rw [e]; simp⟩
  exact ⟨(this (by decide)).1, (this (by decide)).1, fun j _ => by simp [Sp.zero, (this (p := pA) (by decide)).2], fun j _ => by simp [Sp.zero, (this (p := pB) (by decide)).2]⟩
theorem Rep.add {s t : Sp} {D E : ℕ → ℤ} (h : Rep P s D) (h' : Rep P t E) : Rep P (s.add (2 ^ P.k) t) fun i => D i + E i :=
  ⟨(adU_ok redA_ok _ _).1, (adU_ok redB_ok _ _).1, fun j hj => by simp only [Sp.add, (adU_ok redA_ok _ _).2 j hj, h.a j hj, h'.a j hj, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by push_cast; ring,
    fun j hj => by simp only [Sp.add, (adU_ok redB_ok _ _).2 j hj, h.b j hj, h'.b j hj, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by push_cast; ring⟩

local notation "co" => fun (P : Plan) (X Y : ℕ → ℤ) (i : ℕ) => corr (2 ^ P.k) X Y i
theorem Rep.sums (hP : PlanOK P) {α : Type*} (M : List α) {x y : α → Sp} {X Y : α → ℕ → ℤ} (hx : ∀ m, RepR P (x m) (X m)) (hy : ∀ m, Rep P (y m) (Y m)) {t : Sp} {D : ℕ → ℤ} (h : Rep P t D) :
    Rep P (t.sums (2 ^ P.k) (M.map fun m => (x m, y m))) fun i => D i + (M.map fun m => co P (X m) (Y m) i).sum := by
  have A := psum_ok redA_ok (R := 1073741823) (by decide) (by decide) (n := 2 ^ P.k) (((M.map fun m => (x m, y m)).map fun p => (p.1.a, p.2.a)).filter full) t.a h.ra
  have B := psum_ok redB_ok (R := 805306367) (by decide) (by decide) (n := 2 ^ P.k) (((M.map fun m => (x m, y m)).map fun p => (p.1.b, p.2.b)).filter full) t.b h.rb
  refine ⟨A.1, B.1, fun j hj => ?_, fun j hj => ?_⟩
  · refine (A.2 j hj).trans ?_
    rw [full_sum, h.a j hj]
    simp only [Int.cast_add, add_mul, sum_add_distrib]
    refine congrArg _ ?_
    clear A B
    induction M with
    | nil => simp
    | cons m M ih =>
      simp only [List.map_cons, List.sum_cons, Int.cast_add, add_mul, sum_add_distrib] at ih ⊢
      rw [ih, (hx m).a j hj, (hy m).a j hj, corr_z hP.a (X m) (Y m) hj]
  · refine (B.2 j hj).trans ?_
    rw [full_sum, h.b j hj]
    simp only [Int.cast_add, add_mul, sum_add_distrib]
    refine congrArg _ ?_
    clear A B
    induction M with
    | nil => simp
    | cons m M ih =>
      simp only [List.map_cons, List.sum_cons, Int.cast_add, add_mul, sum_add_distrib] at ih ⊢
      rw [ih, (hx m).b j hj, (hy m).b j hj, corr_z hP.b (X m) (Y m) hj]
theorem Rep.sums' (hP : PlanOK P) {α : Type*} (M : List α) {x y : α → Sp} {X Y : α → ℕ → ℤ} {t : Sp} {D : ℕ → ℤ} (h : Rep P t D) (hx : ∀ m, RepR P (x m) (X m)) (hy : ∀ m, Rep P (y m) (Y m)) :
    Rep P (t.sums (2 ^ P.k) (M.map fun m => (x m, y m))) fun i => D i + (M.map fun m => co P (X m) (Y m) i).sum := Rep.sums hP M hx hy h
/-- several products of one job: `k` tells which -/
theorem Rep.sums2 (hP : PlanOK P) {α : Type*} (M : List α) {x y x1 y1 : α → Sp} {X Y X1 Y1 : α → ℕ → ℤ} (hx : ∀ m, RepR P (x m) (X m)) (hy : ∀ m, Rep P (y m) (Y m))
    (hx1 : ∀ m, RepR P (x1 m) (X1 m)) (hy1 : ∀ m, Rep P (y1 m) (Y1 m)) {t : Sp} {D : ℕ → ℤ} (h : Rep P t D) :
    Rep P (t.sums (2 ^ P.k) ((M.map fun m => (x m, y m)) ++ M.map fun m => (x1 m, y1 m))) fun i => D i + (M.map fun m => co P (X m) (Y m) i + co P (X1 m) (Y1 m) i).sum := by
  have := Rep.sums hP (M.map (fun m => (m, false)) ++ M.map fun m => (m, true)) (x := fun q => if q.2 then x1 q.1 else x q.1) (y := fun q => if q.2 then y1 q.1 else y q.1)
    (X := fun q => if q.2 then X1 q.1 else X q.1) (Y := fun q => if q.2 then Y1 q.1 else Y q.1) (fun q => by split <;> [exact hx1 _; exact hx _]) (fun q => by split <;> [exact hy1 _; exact hy _]) h
  simp only [List.map_append, List.map_map, Function.comp_def, if_true, Bool.false_eq_true, if_false, List.sum_append] at this
  exact this.congr fun i _ => by rw [List.sum_map_add]
theorem Rep.sums4 (hP : PlanOK P) {α : Type*} (M : List α) {x y x1 y1 x2 y2 x3 y3 : α → Sp} {X Y X1 Y1 X2 Y2 X3 Y3 : α → ℕ → ℤ} (hx : ∀ m, RepR P (x m) (X m)) (hy : ∀ m, Rep P (y m) (Y m))
    (hx1 : ∀ m, RepR P (x1 m) (X1 m)) (hy1 : ∀ m, Rep P (y1 m) (Y1 m)) (hx2 : ∀ m, RepR P (x2 m) (X2 m)) (hy2 : ∀ m, Rep P (y2 m) (Y2 m)) (hx3 : ∀ m, RepR P (x3 m) (X3 m)) (hy3 : ∀ m, Rep P (y3 m) (Y3 m))
    {t : Sp} {D : ℕ → ℤ} (h : Rep P t D) :
    Rep P (t.sums (2 ^ P.k) ((M.map fun m => (x m, y m)) ++ (M.map fun m => (x1 m, y1 m)) ++ (M.map fun m => (x2 m, y2 m)) ++ M.map fun m => (x3 m, y3 m)))
      fun i => D i + (M.map fun m => co P (X m) (Y m) i + co P (X1 m) (Y1 m) i + co P (X2 m) (Y2 m) i + co P (X3 m) (Y3 m) i).sum := by
  have := Rep.sums hP (M.map (fun m => (m, (0 : Fin 4))) ++ M.map (fun m => (m, (1 : Fin 4))) ++ M.map (fun m => (m, (2 : Fin 4))) ++ M.map fun m => (m, (3 : Fin 4)))
    (x := fun q => match q.2 with | 0 => x q.1 | 1 => x1 q.1 | 2 => x2 q.1 | 3 => x3 q.1) (y := fun q => match q.2 with | 0 => y q.1 | 1 => y1 q.1 | 2 => y2 q.1 | 3 => y3 q.1)
    (X := fun q => match q.2 with | 0 => X q.1 | 1 => X1 q.1 | 2 => X2 q.1 | 3 => X3 q.1) (Y := fun q => match q.2 with | 0 => Y q.1 | 1 => Y1 q.1 | 2 => Y2 q.1 | 3 => Y3 q.1)
    (fun q => by obtain ⟨m, k⟩ := q; fin_cases k <;> [exact hx m; exact hx1 m; exact hx2 m; exact hx3 m]) (fun q => by obtain ⟨m, k⟩ := q; fin_cases k <;> [exact hy m; exact hy1 m; exact hy2 m; exact hy3 m]) h
  simp only [List.map_append, List.map_map, Function.comp_def, List.sum_append] at this
  exact this.congr fun i _ => by simp only [List.sum_map_add]

theorem Rep.back (hP : PlanOK P) {s : Sp} {D : ℕ → ℤ} (h : Rep P s D) (hD : ∀ i < 2 ^ P.k, 2 * |D i| < 11240984676627644417) : ∀ i < 2 ^ P.k, gi (s.back P cvA) i = D i := by
  intro i hi
  obtain ⟨a1, a2⟩ := back_ok redA_ok hP.a h.ra h.a
  obtain ⟨b1, b2⟩ := back_ok redB_ok hP.b h.rb h.b
  have q : ∀ {p : ℕ} {ni : ℕ}, ni * 2 ^ P.k % p = 1 → (2 ^ P.k : ZMod p) * ni = 1 := fun {p ni} h => by
    have : ((ni * 2 ^ P.k : ℕ) : ZMod p) = 1 := by rw [← ZMod.natCast_mod, h, Nat.cast_one]
    push_cast at this; rw [mul_comm]; exact this
  unfold Sp.back gi
  dsimp only
  rw [tab_lt _ _ hi]
  refine crt_ok (redB_ok.lt' _) ?_ ?_ (lt_of_lt_of_eq (hD i hi) (by decide))
  · rw [redA_ok.val, mul_nat (at_lt _ _) hP.la, Nat.cast_mul, at_nat]
    have := a2 i hi; unfold vz at this
    rw [this]; linear_combination (D i : ZMod pA) * q hP.na
  · rw [redB_ok.val, mul_nat (at_lt _ _) hP.lb, Nat.cast_mul, at_nat]
    have := b2 i hi; unfold vz at this
    rw [this]; linear_combination (D i : ZMod pB) * q hP.nb

/-! ### The sums of all jobs -/
/-- one string of the first partner with a mixture: node quantities (corner `b` of the second distance), cell quantities -/
def nodeI (n : ℕ) (m : Array ℤ) (x : Str) (yb : Array ℤ) (y : Mix) (k : ℕ) : ℤ :=
  corr n (gi m) (gi yb) k + (corr n (gi x.dl) (gi y.g) k + corr n (gi x.st) (gi y.dl) k + corr n (gi x.rs) (gi y.u) k + corr n (gi x.up) (gi y.rs) k)
def cellI (n : ℕ) (m : Array ℤ) (x : Str) (y : Mix) (k : ℕ) : ℤ := corr n (gi m) (gi y.ys) k + (corr n (gi x.st) (gi y.eh) k + corr n (gi x.w) (gi y.w) k)

structure AccR (P : Plan) (t : Acc) (a00 a01 a10 a11 l s0 s1 h : ℕ → ℤ) : Prop where
  p00 : Rep P t.p00 a00
  p01 : Rep P t.p01 a01
  p10 : Rep P t.p10 a10
  p11 : Rep P t.p11 a11
  l : Rep P t.l l
  s0 : Rep P t.s0 s0
  s1 : Rep P t.s1 s1
  h : Rep P t.h h

theorem Acc.sum_ok (hP : PlanOK P) : ∀ (L : List (Str × Mix)) (t : Acc) {a00 a01 a10 a11 l s0 s1 h : ℕ → ℤ}, AccR P t a00 a01 a10 a11 l s0 s1 h →
    let S := fun (f : Str × Mix → ℕ → ℤ) (i : ℕ) => (L.map fun x => f x i).sum; let c := corr (2 ^ P.k) (R := ℤ)
    AccR P (Acc.sum (2 ^ P.k) (L.map fun x => x.1.xs P) (L.map fun x => x.2.ys' P) t) (fun i => a00 i + S (fun x => c (gi x.1.m0) (gi x.2.y0)) i) (fun i => a01 i + S (fun x => c (gi x.1.m0) (gi x.2.y1)) i)
      (fun i => a10 i + S (fun x => c (gi x.1.m1) (gi x.2.y0)) i) (fun i => a11 i + S (fun x => c (gi x.1.m1) (gi x.2.y1)) i)
      (fun i => l i + S (fun x k => c (gi x.1.dl) (gi x.2.g) k + c (gi x.1.st) (gi x.2.dl) k + c (gi x.1.rs) (gi x.2.u) k + c (gi x.1.up) (gi x.2.rs) k) i)
      (fun i => s0 i + S (fun x => c (gi x.1.m0) (gi x.2.ys)) i) (fun i => s1 i + S (fun x => c (gi x.1.m1) (gi x.2.ys)) i)
      (fun i => h i + S (fun x k => c (gi x.1.st) (gi x.2.eh) k + c (gi x.1.w) (gi x.2.w) k) i)
  | L, t, _, _, _, _, _, _, _, _, H => by
    have R := fun (f : Str → Array ℤ) (x : Str × Mix) => specR_ok hP (f x.1); have F := fun (f : Mix → Array ℤ) (x : Str × Mix) => specF_ok hP (f x.2)
    have z : ∀ f : XS → YS → Sp × Sp, List.zipWith f (L.map fun x => x.1.xs P) (L.map fun x => x.2.ys' P) = L.map fun x => f (x.1.xs P) (x.2.ys' P) := fun f => by
      rw [List.zipWith_map, List.zipWith_self]
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> unfold Acc.sum <;> simp only [z]
    · exact H.p00.sums' hP L (R _) (F _)
    · exact H.p01.sums' hP L (R _) (F _)
    · exact H.p10.sums' hP L (R _) (F _)
    · exact H.p11.sums' hP L (R _) (F _)
    · refine (Rep.sums4 hP L (R (·.dl)) (F (·.g)) (R (·.st)) (F (·.dl)) (R (·.rs)) (F (·.u)) (R (·.up)) (F (·.rs)) H.l)
    · exact H.s0.sums' hP L (R _) (F _)
    · exact H.s1.sums' hP L (R _) (F _)
    · exact Rep.sums2 hP L (R (·.st)) (F (·.eh)) (R (·.w)) (F (·.w)) H.h

/-! ### Size -/
theorem sup_ok (n : ℕ) (a : Array ℤ) : 0 ≤ sup n a ∧ ∀ i < n, |gi a i| ≤ sup n a := by
  obtain ⟨h1, h2⟩ := maxLt_spec n (fun i => iabs (gi a i)) 0
  exact ⟨h1, fun i hi => le_trans (le_of_eq (Int.natCast_natAbs _).symm) (h2 i hi)⟩
theorem corr_le {n : ℕ} (hn : 0 < n) (x y : Array ℤ) {B : ℤ} (hB : sup n x ≤ B) (k : ℕ) : |corr n (gi x) (gi y) k| ≤ n * (B * sup n y) := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (B * sup n y) fun i hi => ?_).trans (by simp))
  rw [abs_mul]
  exact mul_le_mul (((sup_ok n x).2 i (mem_range.1 hi)).trans hB) ((sup_ok n y).2 _ (Nat.mod_lt _ hn)) (abs_nonneg _) ((sup_ok n x).1.trans hB)
theorem abs_list {α : Type*} (L : List α) (f g : α → ℤ) (h : ∀ x ∈ L, |f x| ≤ g x) : |(L.map f).sum| ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (abs_add_le _ _).trans (add_le_add (h x (by simp)) (ih fun y hy => h y (by simp [hy])))

/-- **The tables are the sums of the correlations.** `L`: strings of the first partner with their mixtures. -/
theorem pairT_ok (hP : PlanOK P) (o : ℤ) (L : List (Str × Mix)) {bX bY : ℤ} (hX : ∀ x ∈ L, x.1.sup (2 ^ P.k) ≤ bX) (hY : (L.map fun x => x.2.sup (2 ^ P.k)).sum ≤ bY) (hX0 : 0 ≤ bX)
    (hr : 2 * (((2 ^ P.k : ℕ) : ℤ) * (bX * bY)) < 11240984676627644417) :
    let n := 2 ^ P.k; let S := fun (f : Str × Mix → ℕ → ℤ) (i : ℕ) => (L.map fun x => f x i).sum
    let T := pairT P cvA o ⟨L.map fun x => x.1.xs P, bX⟩ ⟨L.map fun x => x.2.ys' P, bY⟩
    let tb := fun (N C : Str × Mix → ℕ → ℤ) (k : ℕ) => S N k + S N ((n - k) % n) + max (S C k + S C (n - 1 - k)) (S C ((k + (n - 1)) % n) + S C (n - 1 - (k + (n - 1)) % n)) + o
    ∀ k < n, gi T.1 k = tb (fun x => nodeI n x.1.m0 x.1 x.2.y0 x.2) (fun x => cellI n x.1.m0 x.1 x.2) k ∧ gi T.2.1 k = tb (fun x => nodeI n x.1.m0 x.1 x.2.y1 x.2) (fun x => cellI n x.1.m0 x.1 x.2) k ∧
      gi T.2.2.1 k = tb (fun x => nodeI n x.1.m1 x.1 x.2.y0 x.2) (fun x => cellI n x.1.m1 x.1 x.2) k ∧ gi T.2.2.2 k = tb (fun x => nodeI n x.1.m1 x.1 x.2.y1 x.2) (fun x => cellI n x.1.m1 x.1 x.2) k := by
  intro n S T tb k hk
  have hn : 0 < n := by positivity
  have H := Acc.sum_ok hP L (Acc.zero n) ⟨Rep.zero, Rep.zero, Rep.zero, Rep.zero, Rep.zero, Rep.zero, Rep.zero, Rep.zero⟩
  -- sizes
  have fin : ∀ f : Str × Mix → ℕ → ℤ, (∀ x ∈ L, ∀ i, |f x i| ≤ n * (bX * x.2.sup n)) → ∀ i, 2 * |S f i| < 11240984676627644417 := by
    intro f hf i
    have h1 := abs_list L (fun x => f x i) (fun x => n * (bX * x.2.sup n)) fun x hx => hf x hx i
    have h2 : (L.map fun x => (n : ℤ) * (bX * x.2.sup n)).sum = n * (bX * (L.map fun x => x.2.sup n).sum) := by
      rw [← List.sum_map_mul_left, ← List.sum_map_mul_left]
    have h3 : (n : ℤ) * (bX * (L.map fun x => x.2.sup n).sum) ≤ n * (bX * bY) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hY hX0) (by positivity)
    have : |S f i| ≤ n * (bX * bY) := by rw [h2] at h1; exact h1.trans h3
    have hr' : 2 * ((n : ℤ) * (bX * bY)) < 11240984676627644417 := hr
    linarith
  have bx : ∀ x ∈ L, sup n x.1.m0 ≤ bX ∧ sup n x.1.m1 ≤ bX ∧ sup n x.1.dl ≤ bX ∧ sup n x.1.st ≤ bX ∧ sup n x.1.rs ≤ bX ∧ sup n x.1.up ≤ bX ∧ sup n x.1.w ≤ bX := fun x hx => by
    have := hX x hx; simp only [Str.sup, max_le_iff] at this; tauto
  have nn : ∀ (y : Mix), 0 ≤ sup n y.y0 ∧ 0 ≤ sup n y.y1 ∧ 0 ≤ sup n y.ys ∧ 0 ≤ sup n y.g ∧ 0 ≤ sup n y.dl ∧ 0 ≤ sup n y.u ∧ 0 ≤ sup n y.rs ∧ 0 ≤ sup n y.eh ∧ 0 ≤ sup n y.w := fun y =>
    ⟨(sup_ok _ _).1, (sup_ok _ _).1, (sup_ok _ _).1, (sup_ok _ _).1, (sup_ok _ _).1, (sup_ok _ _).1, (sup_ok _ _).1, (sup_ok _ _).1, (sup_ok _ _).1⟩
  have nd : ∀ (m : Str → Array ℤ) (yb : Mix → Array ℤ), (∀ x ∈ L, sup n (m x.1) ≤ bX) → (∀ y : Mix, sup n (yb y) ≤ sup n y.y0 + sup n y.y1) → ∀ x ∈ L, ∀ i, |nodeI n (m x.1) x.1 (yb x.2) x.2 i| ≤ n * (bX * x.2.sup n) := by
    intro m yb hm hy x hx i
    obtain ⟨-, -, b3, b4, b5, b6, -⟩ := bx x hx
    obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8⟩ := nn x.2
    have e1 := corr_le hn _ (yb x.2) (hm x hx) i; have e2 := corr_le hn _ x.2.g b3 i; have e3 := corr_le hn _ x.2.dl b4 i; have e4 := corr_le hn _ x.2.u b5 i; have e5 := corr_le hn _ x.2.rs b6 i
    have e0 : |nodeI n (m x.1) x.1 (yb x.2) x.2 i| ≤ n * (bX * (sup n (yb x.2) + sup n x.2.g + sup n x.2.dl + sup n x.2.u + sup n x.2.rs)) := by
      unfold nodeI
      rw [abs_le] at *
      constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2, e4.1, e4.2, e5.1, e5.2]
    refine e0.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hX0) (by positivity))
    unfold Mix.sup; have := hy x.2; linarith
  have ce : ∀ (m : Str → Array ℤ), (∀ x ∈ L, sup n (m x.1) ≤ bX) → ∀ x ∈ L, ∀ i, |cellI n (m x.1) x.1 x.2 i| ≤ n * (bX * x.2.sup n) := by
    intro m hm x hx i
    obtain ⟨-, -, -, b4, -, -, b7⟩ := bx x hx
    obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8⟩ := nn x.2
    have e1 := corr_le hn _ x.2.ys (hm x hx) i; have e2 := corr_le hn _ x.2.eh b4 i; have e3 := corr_le hn _ x.2.w b7 i
    have e0 : |cellI n (m x.1) x.1 x.2 i| ≤ n * (bX * (sup n x.2.ys + sup n x.2.eh + sup n x.2.w)) := by
      unfold cellI
      rw [abs_le] at *
      constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2]
    refine e0.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hX0) (by positivity))
    unfold Mix.sup; linarith
  have h0 : ∀ y : Mix, sup n y.y0 ≤ sup n y.y0 + sup n y.y1 := fun y => by linarith [(nn y).2.1]
  have h1 : ∀ y : Mix, sup n y.y1 ≤ sup n y.y0 + sup n y.y1 := fun y => by linarith [(nn y).1]
  have B0 := fun x hx => (bx x hx).1; have B1 := fun x hx => (bx x hx).2.1
  -- one table
  have tbl : ∀ {p l s h : Sp} {N C : Str × Mix → ℕ → ℤ} {Dp Dl Ds Dh : ℕ → ℤ}, Rep P p Dp → Rep P l Dl → Rep P s Ds → Rep P h Dh → (∀ i, Dp i + Dl i = S N i) → (∀ i, Ds i + Dh i = S C i) →
      (∀ x ∈ L, ∀ i, |N x i| ≤ n * (bX * x.2.sup n)) → (∀ x ∈ L, ∀ i, |C x i| ≤ n * (bX * x.2.sup n)) → gi (table n o ((p.add n l).back P cvA) ((s.add n h).back P cvA)) k = tb N C k := by
    intro p l s h N C Dp Dl Ds Dh r1 r2 r3 r4 e1 e2 b1 b2
    have q1 := ((r1.add r2).congr (fun i _ => e1 i)).back hP (fun i _ => fin N b1 i)
    have q2 := ((r3.add r4).congr (fun i _ => e2 i)).back hP (fun i _ => fin C b2 i)
    have m1 : (n - k) % n < n := Nat.mod_lt _ hn
    have m2 : (k + (n - 1)) % n < n := Nat.mod_lt _ hn
    unfold table; unfold gi at q1 q2 ⊢; dsimp only
    rw [tab_lt _ _ hk, tab_lt _ _ hk, tab_lt _ _ m2, q1 k hk, q1 _ m1, q2 k hk, q2 _ (by omega), q2 _ m2, q2 _ (by omega)]
  have as : ∀ (f g h : Str × Mix → ℕ → ℤ), (∀ x i, f x i + g x i = h x i) → ∀ i, (0 + S f i) + (0 + S g i) = S h i := fun f g h e i => by
    simp only [S, zero_add, ← List.sum_map_add, e]
  exact ⟨tbl H.p00 H.l H.s0 H.h (as _ _ _ fun _ _ => rfl) (as _ _ _ fun _ _ => rfl) (nd (·.m0) (·.y0) B0 h0) (ce (·.m0) B0), tbl H.p01 H.l H.s0 H.h (as _ _ _ fun _ _ => rfl) (as _ _ _ fun _ _ => rfl) (nd (·.m0) (·.y1) B0 h1) (ce (·.m0) B0),
    tbl H.p10 H.l H.s1 H.h (as _ _ _ fun _ _ => rfl) (as _ _ _ fun _ _ => rfl) (nd (·.m1) (·.y0) B1 h0) (ce (·.m1) B1), tbl H.p11 H.l H.s1 H.h (as _ _ _ fun _ _ => rfl) (as _ _ _ fun _ _ => rfl) (nd (·.m1) (·.y1) B1 h1) (ce (·.m1) B1)⟩
end SigmaFifteen.Pr
