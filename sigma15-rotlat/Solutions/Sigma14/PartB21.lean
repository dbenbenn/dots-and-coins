import Solutions.Sigma14.PartB20
/-! Part B21: `Neg` from the tables and the rows of boxes. -/
namespace SigmaFourteen.PartB
open Finset

section
variable (NF CF : TabF) (NI RR : ℕ) (L : ℕ → ℕ → ℕ → ℤ) (kap : ℕ → ℤ) (X : ℕ → ℕ → ℕ) (GI : ℕ → ℕ → ℤ) (eI : ℕ → ℕ → ℕ) (A Bc : ℝ → ℝ)

/-- the side function of the node interval `i` -/
noncomputable def sT (i : ℕ) (τ : ℝ) : ℝ :=
  53248 * (pcv (CF i) (X i) (fun p => GI i p) τ - A (pcv (CF i) (X i) (fun p => eI i p) τ)) + 13 * dgq RR L kap i (τ / (len NF i : ℕ))
noncomputable def bT (i : ℕ) (τ : ℝ) : ℝ := 319488 * Bc (pcv (CF i) (X i) (fun p => eI i p) τ)

noncomputable def gT (x : ℝ) : ℝ := pcv (CF (iv NF NI x)) (X (iv NF NI x)) (fun p => GI (iv NF NI x) p) (65536 * x - NF (iv NF NI x))
noncomputable def eT (x : ℝ) : ℝ := pcv (CF (iv NF NI x)) (X (iv NF NI x)) (fun p => eI (iv NF NI x) p) (65536 * x - NF (iv NF NI x))
end

theorem exists_piece {n D : ℕ} {x : ℕ → ℕ} (x0 : x 0 = 0) (xn : x n = D) {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ < D) :
    ∃ p < n, (x p : ℝ) ≤ τ ∧ τ < x (p + 1) := by
  subst xn
  induction n with
  | zero => rw [x0] at h1; simp at h1; linarith
  | succ n ih =>
    rcases lt_or_ge τ (x n) with h | h
    · obtain ⟨p, a, b⟩ := ih h; exact ⟨p, by omega, b⟩
    · exact ⟨n, by omega, h, h1⟩

variable {TG WF RF NF CF SF BF PF : TabF} {NI RR KC : ℕ} {L : ℕ → ℕ → ℕ → ℤ} {kap : ℕ → ℤ} {X : ℕ → ℕ → ℕ} {GI : ℕ → ℕ → ℤ} {eI : ℕ → ℕ → ℕ} {A Bc : ℝ → ℝ}

theorem tot_phi (hm : ∀ i < NI, NF i < NF (i + 1)) (hKC : (KC : ℤ) = 3 * ∑ r ∈ range RR, kap r ^ 2) (hB : Monotone Bc) {i j k : ℕ} (hi : i < NI) (hj : j < NI) (hk : k < NI)
    {a b c : ℝ} (a0 : 0 ≤ a) (a1 : a < len NF i) (b0 : 0 ≤ b) (b1 : b < len NF j) (c0 : 0 ≤ c) (c1 : c < len NF k) (hp : 0 < NF k + c) (h1 : NF k + c ≤ NF j + b) (h2 : NF j + b ≤ NF i + a) :
    638976 * Phi (icert NF NI RR L kap) A Bc (gT NF CF NI X GI) (eT NF CF NI X eI) ((NF i + a) / 65536) ((NF j + b) / 65536) ((NF k + c) / 65536) =
      TotI NF (Gram RR L) (sT NF CF RR L kap X GI eI A) (bT CF X eI Bc) KC i j k a b c := by
  have ivs : ∀ i < NI, ∀ a : ℝ, 0 ≤ a → a < len NF i → iv NF NI ((NF i + a) / 65536) = i ∧ 65536 * ((NF i + a) / 65536) - NF i = a := by
    intro i hi a a0 a1
    have hl : (len NF i : ℝ) = NF (i + 1) - NF i := by unfold len; rw [Nat.cast_sub (hm i hi).le]
    have e : 65536 * ((NF i + a) / 65536) = NF i + a := by ring
    exact ⟨iv_eq hm hi (by rw [e]; linarith) (by rw [e]; linarith), by rw [e]; ring⟩
  obtain ⟨u1, u2⟩ := ivs i hi a a0 a1
  obtain ⟨v1, v2⟩ := ivs j hj b b0 b1
  obtain ⟨w1, w2⟩ := ivs k hk c c0 c1
  have cs : ∀ x y w : ℝ, cosl (x / 65536) (y / 65536) (w / 65536) = cosl x y w := by
    intro x y w; unfold cosl
    rw [show (x / 65536) ^ 2 + (y / 65536) ^ 2 - (w / 65536) ^ 2 = (x ^ 2 + y ^ 2 - w ^ 2) * (1 / 65536 ^ 2) by ring,
      show 2 * (x / 65536) * (y / 65536) = (2 * x * y) * (1 / 65536 ^ 2) by ring, mul_div_mul_right _ _ (by norm_num)]
  unfold Phi TotI Tot sT bT gT eT
  simp only [u1, v1, w1, u2, v2, w2, cs, ← P_at hm hi hj a0 a1 b0 b1 (kap := kap), ← P_at hm hi hk a0 a1 c0 c1 (kap := kap), ← P_at hm hj hk b0 b1 c0 c1 (kap := kap)]
  have d1 := dg_at (RR := RR) (L := L) (kap := kap) hm hi a0 a1
  have d2 := dg_at (RR := RR) (L := L) (kap := kap) hm hj b0 b1
  have d3 := dg_at (RR := RR) (L := L) (kap := kap) hm hk c0 c1
  have eC : 4096 * (icert NF NI RR L kap).C = ∑ r ∈ range RR, (kap r : ℝ) ^ 2 := by
    unfold Cert.C icert; rw [mul_sum]; refine sum_congr rfl fun r _ => ?_; ring
  have hK : (KC : ℝ) = 3 * ∑ r ∈ range RR, (kap r : ℝ) ^ 2 := by exact_mod_cast hKC
  rw [hK, ← eC, ← d1, ← d2, ← d3]
  have mb : ∀ x y : ℝ, min (319488 * Bc x) (319488 * Bc y) = 319488 * Bc (min x y) := fun x y => by
    rw [hB.map_min, mul_min_of_nonneg _ _ (by norm_num)]
  simp only [mb]
  ring

theorem neg_of_rows (T : Tabs TG WF RF NF CF SF BF PF NI (Gram RR L) (sT NF CF RR L kap X GI eI A) (bT CF X eI Bc))
    (P0 : ∀ i < NI, X i 0 = 0 ∧ X i (CF i) = len NF i ∧ (∀ p < CF i, X i p < X i (p + 1)) ∧ ∀ p < CF i, dl (PF i) (2 * p) = X i p ∧ dl (PF i) (2 * p + 1) = X i (p + 1))
    (rows : ∀ i < NI, ∀ j ≤ i, RowOK NF CF PF (Gram RR L) (sT NF CF RR L kap X GI eI A) (bT CF X eI Bc) KC i j)
    (n0 : NF 0 = 0) (n1 : 52 * 65536 < NF NI) (hKC : (KC : ℤ) = 3 * ∑ r ∈ range RR, kap r ^ 2) (hB : Monotone Bc) (hcr : Credit A Bc)
    (hg : ∀ i < NI, ∀ p < CF i, ∀ r : ℝ, 0 < r → r ≤ 52 → (NF i + X i p : ℕ) ≤ 65536 * r → 65536 * r < (NF i + X i (p + 1) : ℕ) →
      10 ^ 7 * (Kbar r - budget) ≤ GI i p ∧ (eI i p : ℝ) ≤ 10 ^ 7 * Ebar r) : PartA3.Neg := by
  have hm : ∀ i < NI, NF i < NF (i + 1) := fun i hi => (T.nod i hi).1
  have dec : ∀ r : ℝ, 0 < r → r ≤ 52 → ∃ i < NI, ∃ a : ℝ, 0 ≤ a ∧ a < len NF i ∧ r = (NF i + a) / 65536 := by
    intro r r0 r1
    obtain ⟨i, hi, h1, h2⟩ := exists_piece (x := NF) n0 rfl (n := NI) (τ := 65536 * r) (by linarith) (by
      have : ((52 * 65536 : ℕ) : ℝ) < NF NI := by exact_mod_cast n1
      push_cast at this; linarith)
    have hl : (len NF i : ℝ) = NF (i + 1) - NF i := by unfold len; rw [Nat.cast_sub (hm i hi).le]
    exact ⟨i, hi, 65536 * r - NF i, by linarith, by rw [hl]; linarith, by ring⟩
  have tab : ∀ r : ℝ, 0 < r → r ≤ 52 → 10 ^ 7 * (Kbar r - budget) ≤ gT NF CF NI X GI r ∧ 0 ≤ eT NF CF NI X eI r ∧ eT NF CF NI X eI r ≤ 10 ^ 7 * Ebar r := by
    intro r r0 r1
    obtain ⟨i, hi, a, a0, a1, rfl⟩ := dec r r0 r1
    obtain ⟨x0, xn, xm, -⟩ := P0 i hi
    obtain ⟨p, hp, p1, p2⟩ := exists_piece x0 xn a0 a1
    have hl : (len NF i : ℝ) = NF (i + 1) - NF i := by unfold len; rw [Nat.cast_sub (hm i hi).le]
    have e : 65536 * ((NF i + a) / 65536) = NF i + a := by ring
    have h1 : iv NF NI ((NF i + a) / 65536) = i := iv_eq hm hi (by rw [e]; linarith) (by rw [e]; linarith)
    have := hg i hi p hp _ r0 r1 (by rw [e]; push_cast; linarith) (by rw [e]; push_cast; linarith)
    unfold gT eT
    rw [h1, e, add_sub_cancel_left, pcv_eq xm hp _ p1 p2, pcv_eq xm hp _ p1 p2]
    exact ⟨this.1, by positivity, this.2⟩
  refine neg_of_triangles (10 ^ 7) (by norm_num) (icert NF NI RR L kap) (by change 0 < 33; norm_num) A Bc (gT NF CF NI X GI) (eT NF CF NI X eI) hcr
    (fun r a b => (tab r a b).1) (fun r a b => (tab r a b).2.1) (fun r a b => (tab r a b).2.2) ?_
  intro x y z z0 zy yx x52 tr
  obtain ⟨i, hi, a, a0, a1, rfl⟩ := dec x (by linarith) x52
  obtain ⟨j, hj, b, b0, b1, rfl⟩ := dec y (by linarith) (by linarith)
  obtain ⟨k, hk, c, c0, c1, rfl⟩ := dec z z0 (by linarith)
  have p2 : 0 < NF k + c := by linarith
  have o1 : NF k + c ≤ NF j + b := by linarith
  have o2 : NF j + b ≤ NF i + a := by linarith
  have ord : ∀ i < NI, ∀ j < NI, ∀ a b : ℝ, 0 ≤ a → b < len NF j → NF i + a ≤ NF j + b → i ≤ j := by
    intro i hi j hj a b a0 b1 h
    by_contra hlt
    have : NF (j + 1) ≤ NF i := nod_mono hm _ _ (by omega) (by omega)
    have : (NF (j + 1) : ℝ) ≤ NF i := by exact_mod_cast this
    have hl : (len NF j : ℝ) = NF (j + 1) - NF j := by unfold len; rw [Nat.cast_sub (hm j hj).le]
    linarith
  have hkj := ord k hk j hj c b c0 b1 o1
  have hji := ord j hj i hi b a b0 a1 o2
  have ip : ∀ i < NI, ∀ a : ℝ, 0 ≤ a → a < len NF i → InPc (PF i) 0 (CF i) a := by
    intro i hi a a0 a1
    obtain ⟨x0, xn, xm, hP⟩ := P0 i hi
    obtain ⟨p, hp, p1, p2⟩ := exists_piece x0 xn a0 a1
    exact ⟨p, by omega, by omega, by rw [(hP p hp).1]; exact p1, by rw [(hP p hp).2]; exact p2⟩
  have R := rows i hi j hji k hkj a b c (ip i hi a a0 a1) (ip j hj b b0 b1) (ip k hk c c0 c1) p2 o1 o2 (by linarith)
  rw [← tot_phi hm hKC hB hi hj hk a0 a1 b0 b1 c0 c1 p2 o1 o2] at R
  linarith
end SigmaFourteen.PartB
