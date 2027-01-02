import Solutions.Sigma14.PartG5
/-!
# The list of copies at the start, and the images of a box
-/
set_option autoImplicit false
namespace SigmaFourteen.PartG
open MeasureTheory Set PartC1 PartC2 Check PartD

noncomputable section
set_option maxRecDepth 20000

variable {x0 w1 w2 : PQ} {b : Bp}

/-- the copies that can cut a point of the sector -/
lemma near_z {y z : PQ} (hy : y ∈ Core ∩ Cone 0 (1 / 3)) (hz : nsq z ≤ 2 * ip y z) : -(16 / 100) ≤ z.1 ∧ z.1 ≤ 207 / 100 ∧ -(6 / 10) ≤ z.2 ∧ z.2 ≤ 9 / 10 := by
  obtain ⟨⟨-, hc⟩, h1, h2, h3⟩ := hy
  obtain ⟨p, q⟩ := y
  obtain ⟨u, w⟩ := z
  simp only [nsq, ip, cap] at *
  have q0 : 0 ≤ q := by linarith
  have key : (u - p) ^ 2 + 3 * (w - q) ^ 2 ≤ p ^ 2 + 3 * q ^ 2 := by nlinarith
  have p1 : p ≤ 103 / 100 := by nlinarith [sq_nonneg q]
  have qq : 3 * q ^ 2 ≤ p ^ 2 / 3 := by nlinarith
  have q1 : q ≤ 298 / 1000 := by nlinarith
  have a1 : (u - p) ^ 2 ≤ (103 / 100) ^ 2 := by nlinarith [sq_nonneg (w - q)]
  have a2 : (w - q) ^ 2 ≤ (595 / 1000) ^ 2 := by nlinarith [sq_nonneg (u - p)]
  have b1 := abs_le.1 (abs_le_of_sq_le_sq a1 (by norm_num))
  have b2 := abs_le.1 (abs_le_of_sq_le_sq a2 (by norm_num))
  refine ⟨?_, by linarith, by linarith, by linarith⟩
  by_contra hu
  have hu : u < -(16 / 100) := not_le.1 hu
  have c1 : p < 87 / 100 := by linarith
  have c2 : (p + 16 / 100) ^ 2 ≤ (u - p) ^ 2 := by nlinarith
  have c3 : (u - p) ^ 2 ≤ p ^ 2 + p ^ 2 / 3 := by nlinarith [sq_nonneg (w - q)]
  nlinarith

lemma mem_cand {a b : ℕ} {l : List Cp} {c : Cp} : c ∈ cand a b l ↔ ((a + b) % 2 = 0 ∧ c = ⟨a * U, b * U⟩) ∨ c ∈ l := by
  have e : cand a b l = if (Nat.beq (Nat.land (a + b) 1) 0) = true then ⟨a * U, b * U⟩ :: l else l := by
    unfold cand
    generalize Nat.beq (Nat.land (Nat.add a b) (nat_lit 1)) (nat_lit 0) = q
    cases q <;> rfl
  have e2 : Nat.land (a + b) 1 = (a + b) % 2 := Nat.and_one_is_mod _
  rw [e, e2]
  split_ifs with h
  · have := Nat.eq_of_beq_eq_true h
    simp [this]
  · have : (a + b) % 2 ≠ 0 := fun h' => h (by rw [h']; rfl)
    simp [this]

lemma mem_lst {a b : ℕ} {c : Cp} : c ∈ lst a b ↔ ∃ i j, i < 4 ∧ j < 2 ∧ (a + i + (b + j)) % 2 = 0 ∧ c = ⟨(a + i) * U, (b + j) * U⟩ := by
  have e : lst a b = cand (a + 0) (b + 0) (cand (a + 1) (b + 0) (cand (a + 2) (b + 0) (cand (a + 3) (b + 0) (cand (a + 0) (b + 1) (cand (a + 1) (b + 1) (cand (a + 2) (b + 1) (cand (a + 3) (b + 1) []))))))) := rfl
  rw [e]; simp only [mem_cand, List.not_mem_nil, or_false]
  constructor
  · rintro (h | h | h | h | h | h | h | h)
    exacts [⟨0, 0, by norm_num, by norm_num, h⟩, ⟨1, 0, by norm_num, by norm_num, h⟩, ⟨2, 0, by norm_num, by norm_num, h⟩, ⟨3, 0, by norm_num, by norm_num, h⟩,
      ⟨0, 1, by norm_num, by norm_num, h⟩, ⟨1, 1, by norm_num, by norm_num, h⟩, ⟨2, 1, by norm_num, by norm_num, h⟩, ⟨3, 1, by norm_num, by norm_num, h⟩]
  · rintro ⟨i, j, hi, hj, h⟩
    interval_cases j <;> interval_cases i
    exacts [.inl h, .inr (.inl h), .inr (.inr (.inl h)), .inr (.inr (.inr (.inl h))), .inr (.inr (.inr (.inr (.inl h)))), .inr (.inr (.inr (.inr (.inr (.inl h))))),
      .inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))), .inr (.inr (.inr (.inr (.inr (.inr (.inr h))))))]

lemma cpv_mul (a b : ℕ) : cpv ⟨a * U, b * U⟩ = ((a : ℝ) - 16, (b : ℝ) - 16) := by
  unfold cpv xr; push_cast; rw [eU]; ext <;> simp

lemma shr_real {P : ℕ} (h : (P : ℝ) ≤ 32 * 2 ^ 40) : ((Nat.shiftRight (32 * U - P) 40 : ℕ) : ℝ) ≤ 32 - (P : ℝ) / 2 ^ 40 ∧ 32 - (P : ℝ) / 2 ^ 40 ≤ (Nat.shiftRight (32 * U - P) 40 : ℕ) + 1 := by
  have e : Nat.shiftRight (32 * U - P) 40 = (32 * U - P) / 2 ^ 40 := Nat.shiftRight_eq_div_pow _ _
  have hP : P ≤ 32 * U := by
    have : (P : ℝ) ≤ ((32 * U : ℕ) : ℝ) := by push_cast; rw [eU]; exact h
    exact_mod_cast this
  have eR : ((32 * U - P : ℕ) : ℝ) / ((2 ^ 40 : ℕ) : ℝ) = 32 - (P : ℝ) / 2 ^ 40 := by
    rw [Nat.cast_sub hP]; push_cast; rw [eU]; ring
  rw [e, ← eR]
  have := floor_ge (32 * U - P) (2 ^ 40) (by positivity)
  exact ⟨Nat.cast_div_le, by exact_mod_cast this⟩

lemma lsb_ok (hB : BOK b x0 w1 w2) (hM : (b.M : ℝ) / 2 ^ 80 ≤ 1 / 100) (h1 : |x0.1| ≤ 4) (h2 : |x0.2| ≤ 4) : LL x0 w1 w2 0 512 (lsb b.p0 b.q0) := by
  intro s t hst
  have ee := (nsq_box hst hB.m1 hB.m2).trans hM
  have ex : pt x0 w1 w2 s t = x0 + (s * w1.1 + t * w2.1, s * w1.2 + t * w2.2) := rfl
  rw [ex]
  generalize (s * w1.1 + t * w2.1, s * w1.2 + t * w2.2) = e at ee
  have e1 : |e.1| ≤ 1 / 10 := abs_le_of_sq_le_sq (by simp only [nsq] at ee; nlinarith [sq_nonneg e.2]) (by norm_num)
  have e2 : |e.2| ≤ 6 / 100 := abs_le_of_sq_le_sq (by simp only [nsq] at ee; nlinarith [sq_nonneg e.1]) (by norm_num)
  have x1 : x0.1 = (b.p0 : ℝ) / 2 ^ 40 - 16 := by rw [← hB.e0]; rfl
  have x2 : x0.2 = (b.q0 : ℝ) / 2 ^ 40 - 16 := by rw [← hB.e0]; rfl
  rw [abs_le] at h1 h2 e1 e2
  have P1 : (b.p0 : ℝ) ≤ 32 * 2 ^ 40 := by
    have : (b.p0 : ℝ) / 2 ^ 40 ≤ 32 := by linarith [h1.2]
    rwa [div_le_iff₀ (by positivity)] at this
  have P2 : (b.q0 : ℝ) ≤ 32 * 2 ^ 40 := by
    have : (b.q0 : ℝ) / 2 ^ 40 ≤ 32 := by linarith [h2.2]
    rwa [div_le_iff₀ (by positivity)] at this
  obtain ⟨a1, a2⟩ := shr_real P1
  obtain ⟨b1, b2⟩ := shr_real P2
  have el : lsb b.p0 b.q0 = lst (Nat.shiftRight (32 * U - b.p0) 40) (Nat.shiftRight (32 * U - b.q0) 40) := rfl
  rw [el]
  generalize Nat.shiftRight (32 * U - b.p0) 40 = A at *
  generalize Nat.shiftRight (32 * U - b.q0) 40 = C at *
  have a1' : (A : ℝ) - 16 ≤ -x0.1 := by linarith
  have a2' : -x0.1 ≤ (A : ℝ) - 15 := by linarith
  have b1' : (C : ℝ) - 16 ≤ -x0.2 := by linarith
  have b2' : -x0.2 ≤ (C : ℝ) - 15 := by linarith
  clear a1 a2 b1 b2 P1 P2 x1 x2 el ex hB hM ee
  have v0 : vr 0 = 0 := by unfold vr; norm_num
  have v5 : vr 512 = 1 / 3 := by unfold vr; norm_num
  rw [v0, v5]
  refine ⟨fun c hc => ?_, fun c hc => ?_, fun y hy i j hij => ?_⟩
  · obtain ⟨i, j, -, -, hp, rfl⟩ := mem_lst.1 hc
    refine ⟨((A : ℤ) + i - (C + j)) / 2, (C : ℤ) + j - 16, ?_⟩
    rw [cpv_mul]
    have : 2 * (((A : ℤ) + i - (C + j)) / 2) = (A : ℤ) + i - (C + j) := by omega
    have : 2 * (((((A : ℤ) + i - (C + j)) / 2 : ℤ)) : ℝ) = (A : ℝ) + i - (C + j) := by exact_mod_cast this
    unfold latPt; rw [this]; push_cast; ext <;> simp only <;> ring
  · obtain ⟨i, j, hi, hj, hp, rfl⟩ := mem_lst.1 hc
    rw [cpv_mul]
    have hi' : (i : ℝ) ≤ 3 := by exact_mod_cast (by omega : i ≤ 3)
    have hj' : (j : ℝ) ≤ 1 := by exact_mod_cast (by omega : j ≤ 1)
    have i0 : (0 : ℝ) ≤ i := by positivity
    have j0 : (0 : ℝ) ≤ j := by positivity
    simp only [nsq, Prod.fst_add, Prod.snd_add]; push_cast
    have u : |x0.1 + e.1 + ((A : ℝ) + i - 16)| ≤ 31 / 10 := abs_le.2 ⟨by linarith [e1.1], by linarith [e1.2]⟩
    have w : |x0.2 + e.2 + ((C : ℝ) + j - 16)| ≤ 107 / 100 := abs_le.2 ⟨by linarith [e2.1], by linarith [e2.2]⟩
    have u2 := sq_le_sq' (abs_le.1 u).1 (abs_le.1 u).2
    have w2 := sq_le_sq' (abs_le.1 w).1 (abs_le.1 w).2
    linarith
  · obtain ⟨z1, z2, z3, z4⟩ := near_z hy hij
    simp only [latPt, Prod.fst_add, Prod.snd_add] at z1 z2 z3 z4
    have m1 : (A : ℤ) - 1 < 2 * i + j + 16 := by
      have : ((A : ℤ) : ℝ) - 1 < 2 * (i : ℝ) + j + 16 := by push_cast; linarith [e1.2]
      exact_mod_cast this
    have m2 : 2 * i + j + 16 < (A : ℤ) + 4 := by
      have : 2 * (i : ℝ) + j + 16 < ((A : ℤ) : ℝ) + 4 := by push_cast; linarith [e1.1]
      exact_mod_cast this
    have m3 : (C : ℤ) - 1 < j + 16 := by
      have : ((C : ℤ) : ℝ) - 1 < (j : ℝ) + 16 := by push_cast; linarith [e2.2]
      exact_mod_cast this
    have m4 : j + 16 < (C : ℤ) + 2 := by
      have : (j : ℝ) + 16 < ((C : ℤ) : ℝ) + 2 := by push_cast; linarith [e2.1]
      exact_mod_cast this
    obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = 2 * i + j + 16 - A := ⟨(2 * i + j + 16 - A).toNat, by omega⟩
    obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = j + 16 - C := ⟨(j + 16 - C).toNat, by omega⟩
    refine ⟨⟨(A + m) * U, (C + n) * U⟩, mem_lst.2 ⟨m, n, by omega, by omega, by omega, rfl⟩, ?_⟩
    rw [cpv_mul]
    have hm' : (m : ℝ) = 2 * i + j + 16 - A := by exact_mod_cast hm
    have hn' : (n : ℝ) = j + 16 - C := by exact_mod_cast hn
    push_cast; rw [hm', hn']; unfold latPt; ext <;> simp only <;> ring

/-! ### The images of a box -/

/-- a corner: even, and not far -/
def Good (P Q : ℕ) : Prop := (P + Q) % 2 = 0 ∧ nsq (xr P Q) ≤ 16

lemma nsq_rotL (x : PQ) : nsq (rotL x) = nsq x := by simp only [nsq, rotL]; ring
lemma nsq_refL (x : PQ) : nsq (refL x) = nsq x := by simp only [nsq, refL]; ring

lemma two_B : 2 * B = 32 * 2 ^ 40 := rfl

lemma Good.bd {P Q : ℕ} (h : Good P Q) : 12 * 2 ^ 40 ≤ P ∧ P ≤ 20 * 2 ^ 40 ∧ 12 * 2 ^ 40 ≤ Q ∧ Q ≤ 20 * 2 ^ 40 := by
  obtain ⟨-, h⟩ := h
  simp only [nsq, xr] at h
  have a := abs_le.1 (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg ((Q : ℝ) / 2 ^ 40 - 16)] : ((P : ℝ) / 2 ^ 40 - 16) ^ 2 ≤ 4 ^ 2) (by norm_num))
  have b := abs_le.1 (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg ((P : ℝ) / 2 ^ 40 - 16)] : ((Q : ℝ) / 2 ^ 40 - 16) ^ 2 ≤ 4 ^ 2) (by norm_num))
  have f : ∀ X : ℕ, -4 ≤ (X : ℝ) / 2 ^ 40 - 16 → (X : ℝ) / 2 ^ 40 - 16 ≤ 4 → 12 * 2 ^ 40 ≤ X ∧ X ≤ 20 * 2 ^ 40 := fun X h1 h2 => by
    have h1 : 12 ≤ (X : ℝ) / 2 ^ 40 := by linarith
    have h2 : (X : ℝ) / 2 ^ 40 ≤ 20 := by linarith
    rw [le_div_iff₀ (by positivity)] at h1
    rw [div_le_iff₀ (by positivity)] at h2
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  exact ⟨(f P a.1 a.2).1, (f P a.1 a.2).2, (f Q b.1 b.2).1, (f Q b.1 b.2).2⟩

lemma rP_eq (P Q : ℕ) : rP P Q = (P + 3 * Q - 2 * B) / 2 := rfl
lemma rQ_eq (P Q : ℕ) : rQ P Q = (Q + 2 * B - P) / 2 := rfl
lemma fQ_eq (Q : ℕ) : fQ Q = 2 * B - Q := rfl

lemma Good.rot {P Q : ℕ} (h : Good P Q) : xr (rP P Q) (rQ P Q) = rotL (xr P Q) ∧ Good (rP P Q) (rQ P Q) := by
  obtain ⟨p1, p2, q1, q2⟩ := h.bd
  obtain ⟨h0, h16⟩ := h
  have a : 2 * rP P Q + 32 * 2 ^ 40 = P + 3 * Q := by rw [rP_eq, two_B]; omega
  have b : 2 * rQ P Q + P = Q + 32 * 2 ^ 40 := by rw [rQ_eq, two_B]; omega
  have par : (rP P Q + rQ P Q) % 2 = 0 := by omega
  have a' : 2 * (rP P Q : ℝ) + 32 * 2 ^ 40 = P + 3 * Q := by exact_mod_cast a
  have b' : 2 * (rQ P Q : ℝ) + P = Q + 32 * 2 ^ 40 := by exact_mod_cast b
  have a'' : (rP P Q : ℝ) = (P + 3 * Q - 32 * 2 ^ 40) / 2 := by linarith
  have b'' : (rQ P Q : ℝ) = (Q + 32 * 2 ^ 40 - P) / 2 := by linarith
  have e : xr (rP P Q) (rQ P Q) = rotL (xr P Q) := by
    unfold xr rotL; rw [a'', b'']; ext <;> simp only <;> ring
  exact ⟨e, par, by rw [e, nsq_rotL]; exact h16⟩

lemma Good.ref {P Q : ℕ} (h : Good P Q) : xr P (fQ Q) = refL (xr P Q) ∧ Good P (fQ Q) := by
  obtain ⟨p1, p2, q1, q2⟩ := h.bd
  obtain ⟨h0, h16⟩ := h
  have b : fQ Q + Q = 32 * 2 ^ 40 := by rw [fQ_eq, two_B]; omega
  have par : (P + fQ Q) % 2 = 0 := by omega
  have b' : (fQ Q : ℝ) + Q = 32 * 2 ^ 40 := by exact_mod_cast b
  have b'' : (fQ Q : ℝ) = 32 * 2 ^ 40 - Q := by linarith
  have e : xr P (fQ Q) = refL (xr P Q) := by
    unfold xr refL; rw [b'']; ext <;> simp only <;> ring
  exact ⟨e, par, by rw [e, nsq_refL]; exact h16⟩

/-- a box that can be turned -/
structure GB (b : Bp) (x0 w1 w2 : PQ) : Prop where
  bok : BOK b x0 w1 w2
  hM : (b.M : ℝ) / 2 ^ 80 ≤ 1 / 100
  g0 : Good b.p0 b.q0
  g1 : Good b.p1 b.q1
  g2 : Good b.p2 b.q2
  g3 : Good b.p3 b.q3
  g4 : Good b.p4 b.q4

lemma rotL_add (x y : PQ) : rotL (x + y) = rotL x + rotL y := by ext <;> simp only [rotL, Prod.fst_add, Prod.snd_add] <;> ring
lemma rotL_sub (x y : PQ) : rotL (x - y) = rotL x - rotL y := by ext <;> simp only [rotL, Prod.fst_sub, Prod.snd_sub] <;> ring
lemma refL_add (x y : PQ) : refL (x + y) = refL x + refL y := by ext <;> simp only [refL, Prod.fst_add, Prod.snd_add] <;> ring
lemma refL_sub (x y : PQ) : refL (x - y) = refL x - refL y := by ext <;> simp only [refL, Prod.fst_sub, Prod.snd_sub] <;> ring
lemma rotL_pt (x0 w1 w2 : PQ) (s t : ℝ) : rotL (pt x0 w1 w2 s t) = pt (rotL x0) (rotL w1) (rotL w2) s t := by
  ext <;> simp only [rotL, pt, Prod.fst_add, Prod.snd_add] <;> ring
lemma refL_pt (x0 w1 w2 : PQ) (s t : ℝ) : refL (pt x0 w1 w2 s t) = pt (refL x0) (refL w1) (refL w2) s t := by
  ext <;> simp only [refL, pt, Prod.fst_add, Prod.snd_add] <;> ring

lemma GB.mk' {p0 q0 p1 q1 p2 q2 p3 q3 p4 q4 M : ℕ} (e0 : xr p0 q0 = x0) (e1 : xr p1 q1 = x0 + w1) (e2 : xr p2 q2 = x0 + w2) (e3 : xr p3 q3 = x0 - w1) (e4 : xr p4 q4 = x0 - w2)
    (m1 : nsq w1 = (M : ℝ) / 2 ^ 80) (m2 : nsq w2 = (M : ℝ) / 2 ^ 80) (hM : (M : ℝ) / 2 ^ 80 ≤ 1 / 100) (g0 : Good p0 q0) (g1 : Good p1 q1) (g2 : Good p2 q2) (g3 : Good p3 q3)
    (g4 : Good p4 q4) : GB ⟨p0, q0, p1, q1, p2, q2, p3, q3, p4, q4, M⟩ x0 w1 w2 := ⟨⟨e0, e1, e2, e3, e4, m1, m2⟩, hM, g0, g1, g2, g3, g4⟩

lemma rotB_eq (b : Bp) : rotB b = ⟨rP b.p0 b.q0, rQ b.p0 b.q0, rP b.p1 b.q1, rQ b.p1 b.q1, rP b.p2 b.q2, rQ b.p2 b.q2, rP b.p3 b.q3, rQ b.p3 b.q3, rP b.p4 b.q4, rQ b.p4 b.q4, b.M⟩ := rfl
lemma refB_eq (b : Bp) : refB b = ⟨b.p0, fQ b.q0, b.p1, fQ b.q1, b.p2, fQ b.q2, b.p3, fQ b.q3, b.p4, fQ b.q4, b.M⟩ := rfl

lemma GB.rot (h : GB b x0 w1 w2) : GB (rotB b) (rotL x0) (rotL w1) (rotL w2) := by
  rw [rotB_eq]
  exact GB.mk' (h.g0.rot.1.trans (by rw [h.bok.e0])) (h.g1.rot.1.trans (by rw [h.bok.e1, rotL_add])) (h.g2.rot.1.trans (by rw [h.bok.e2, rotL_add]))
    (h.g3.rot.1.trans (by rw [h.bok.e3, rotL_sub])) (h.g4.rot.1.trans (by rw [h.bok.e4, rotL_sub])) ((nsq_rotL _).trans h.bok.m1) ((nsq_rotL _).trans h.bok.m2)
    h.hM h.g0.rot.2 h.g1.rot.2 h.g2.rot.2 h.g3.rot.2 h.g4.rot.2

lemma GB.ref (h : GB b x0 w1 w2) : GB (refB b) (refL x0) (refL w1) (refL w2) := by
  rw [refB_eq]
  exact GB.mk' (h.g0.ref.1.trans (by rw [h.bok.e0])) (h.g1.ref.1.trans (by rw [h.bok.e1, refL_add])) (h.g2.ref.1.trans (by rw [h.bok.e2, refL_add]))
    (h.g3.ref.1.trans (by rw [h.bok.e3, refL_sub])) (h.g4.ref.1.trans (by rw [h.bok.e4, refL_sub])) ((nsq_refL _).trans h.bok.m1) ((nsq_refL _).trans h.bok.m2)
    h.hM h.g0.ref.2 h.g1.ref.2 h.g2.ref.2 h.g3.ref.2 h.g4.ref.2

lemma GB.lsb (h : GB b x0 w1 w2) : LL x0 w1 w2 0 512 (lsb b.p0 b.q0) := by
  have hn := h.g0.2
  rw [h.bok.e0] at hn
  simp only [nsq] at hn
  exact lsb_ok h.bok h.hM (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg x0.2]) (by norm_num)) (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg x0.1]) (by norm_num))

lemma vc0_eq : vc0 = cellVc 0 512 := rfl
lemma sec_eq (b : Bp) (h a0 a1 a2 : ℕ) (k : K3) : sec b h a0 a1 a2 k = tv b (nat_lit 60) (lsb b.p0 b.q0) vc0 h a0 a1 a2 k := rfl

/-- one sector -/
theorem sec_sound (hb : GB b x0 w1 w2) (h a0 a1 a2 : ℕ) (k : K3) : Res x0 w1 w2 0 512 (sec b h a0 a1 a2 k) k a0 a1 a2 := by
  rw [sec_eq, vc0_eq]
  exact tv_sound hb.bok _ _ 0 512 h a0 a1 a2 k (by norm_num) le_rfl hb.lsb

end
end SigmaFourteen.PartG
