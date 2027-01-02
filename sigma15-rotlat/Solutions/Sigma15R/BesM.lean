import Solutions.Sigma15R.BesL
import Solutions.Sigma15R.PrA
/-! # The far bounds from the scans

Hypotheses are the theorems of part B (`s3 ≤ ser1`, `nb ≤ ser1`) and part C (`OneHyp`, `TwoHyp`); everything else is a check that is run. -/
set_option autoImplicit false
set_option maxRecDepth 100000
noncomputable section
namespace SigmaFifteen.Bes
open SigmaFourteen SigmaFourteen.Rotlat SigmaFifteen.FarR Set

/-! ### One partner -/
def onOf (u : ℕ) (c0 : ℤ) (l : List (ℕ × ℤ)) : On := mkOn (rnd0 u c0 l) (rnd u l)
def shs (l : List (ℕ × ℤ)) : Bool := shsOK (l.map fun t => mkSh t.1)
theorem shs_N4 {l : List (ℕ × ℤ)} (h : shs l = true) : ∀ t ∈ l, 4 ≤ t.1 := fun t ht => (shsOK_sound h (mkSh t.1) (List.mem_map.2 ⟨t, ht, rfl⟩)).N4
theorem onOf_ok {u : ℕ} {c0 : ℤ} {l : List (ℕ × ℤ)} (h : shs l = true) : OnR (onOf u c0 l) (rnd0 u c0 l / 2 ^ 24) (toR1 (rnd u l)) := mkOn_ok (by
  unfold rnd; rw [List.map_map]; exact h)

/-- **a function below a one-partner series, all distances from `j0 / 2^e0` on** -/
theorem one_field {f : ℝ → ℝ} {u : ℕ} {c0 : ℤ} {l : List (ℕ × ℤ)} (hf : ∀ r, 0 < r → f r ≤ ser1 (c0 / 2 ^ (24 + u)) (toR u l) r) (hs : shs l = true)
    {t : ℤ} {e0 j0 e1 j1 : ℕ} {bl : List (ℕ × ℕ × ℕ)} (h56 : 56 * 2 ^ e0 ≤ j0) (hc : chain e1 j1 e0 j0 bl = true) (hb : ∀ b ∈ bl, blkO (onOf u c0 l) t b.1 b.2.1 b.2.2 = true) (ht : tailO (onOf u c0 l) t e1 j1 = true)
    {r : ℝ} (hr : (j0 : ℝ) / 2 ^ e0 ≤ r) : f r ≤ t / 2 ^ 16 := by
  have : (56 : ℝ) ≤ (j0 : ℝ) / 2 ^ e0 := by rw [le_div_iff₀ (by positivity)]; exact_mod_cast h56
  exact (hf r (by linarith)).trans ((rnd_ok (shs_N4 hs) (by linarith)).trans (one_all (onOf_ok hs) hc hb ht hr))

/-- `a l + b l'` for series with the same shells -/
def mix (a b : ℤ) (l l' : List (ℕ × ℤ)) : List (ℕ × ℤ) := List.zipWith (fun s t => (s.1, a * s.2 + b * t.2)) l l'
theorem mix_eq (a b : ℤ) (D r : ℝ) : ∀ l l' : List (ℕ × ℤ), l.map Prod.fst = l'.map Prod.fst →
    (((mix a b l l').map fun t => (t.1, (t.2 : ℝ) / D)).map fun t => t.2 * BJ 0 (wn t.1 * r)).sum =
      a * ((l.map fun t => (t.1, (t.2 : ℝ) / D)).map fun t => t.2 * BJ 0 (wn t.1 * r)).sum + b * ((l'.map fun t => (t.1, (t.2 : ℝ) / D)).map fun t => t.2 * BJ 0 (wn t.1 * r)).sum
  | [], [], _ => by simp [mix]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | s :: l, t :: l', h => by
    simp only [List.map_cons, List.cons.injEq] at h
    have ih := mix_eq a b D r l l' h.2
    simp only [mix, List.zipWith_cons_cons, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, ← h.1]; push_cast; ring
theorem half_unit (u : ℕ) (c0 : ℤ) (l : List (ℕ × ℤ)) (r : ℝ) : ser1 (c0 / 2 ^ (24 + (u + 1))) (toR (u + 1) l) r = ser1 (c0 / 2 ^ (24 + u)) (toR u l) r / 2 := by
  have e : ∀ c : ℝ, c / 2 ^ (24 + (u + 1)) = c / 2 ^ (24 + u) / 2 := fun c => by rw [← add_assoc, pow_succ]; field_simp
  have k : ∀ l : List (ℕ × ℤ), ((toR (u + 1) l).map fun t => t.2 * BJ 0 (wn t.1 * r)).sum = ((toR u l).map fun t => t.2 * BJ 0 (wn t.1 * r)).sum / 2 := fun l => by
    induction l with
    | nil => simp [toR]
    | cons t l ih => simp only [toR, List.map_cons, List.sum_cons] at ih ⊢; rw [ih, e]; ring
  unfold ser1; rw [k, e]; ring
/-- the sum `f + g` -/
theorem mix_one {f g : ℝ → ℝ} {u : ℕ} {c0 d0 : ℤ} {l l' : List (ℕ × ℤ)} (hN : l.map Prod.fst = l'.map Prod.fst) (hf : ∀ r, 0 < r → f r ≤ ser1 (c0 / 2 ^ (24 + u)) (toR u l) r)
    (hg : ∀ r, 0 < r → g r ≤ ser1 (d0 / 2 ^ (24 + u)) (toR u l') r) : ∀ r, 0 < r → f r + g r ≤ ser1 (((1 * c0 + 1 * d0 : ℤ) : ℝ) / 2 ^ (24 + u)) (toR u (mix 1 1 l l')) r := fun r hr => by
  have m := mix_eq 1 1 (2 ^ (24 + u)) r l l' hN
  have a := hf r hr; have b := hg r hr
  unfold ser1 toR at a b ⊢; rw [m]; push_cast; simp only [one_mul]; rw [add_div]; linarith
/-- the sum `f + g / 2` -/
theorem mix_two {f g : ℝ → ℝ} {u : ℕ} {c0 d0 : ℤ} {l l' : List (ℕ × ℤ)} (hN : l.map Prod.fst = l'.map Prod.fst) (hf : ∀ r, 0 < r → f r ≤ ser1 (c0 / 2 ^ (24 + u)) (toR u l) r)
    (hg : ∀ r, 0 < r → g r ≤ ser1 (d0 / 2 ^ (24 + u)) (toR u l') r) : ∀ r, 0 < r → f r + g r / 2 ≤ ser1 (((2 * c0 + 1 * d0 : ℤ) : ℝ) / 2 ^ (24 + (u + 1))) (toR (u + 1) (mix 2 1 l l')) r := fun r hr => by
  have m := mix_eq 2 1 (2 ^ (24 + (u + 1))) r l l' hN
  have a := hf r hr; have b := hg r hr
  have a' := half_unit u c0 l r; have b' := half_unit u d0 l' r
  have e : ser1 (((2 * c0 + 1 * d0 : ℤ) : ℝ) / 2 ^ (24 + (u + 1))) (toR (u + 1) (mix 2 1 l l')) r = 2 * ser1 (c0 / 2 ^ (24 + (u + 1))) (toR (u + 1) l) r + ser1 (d0 / 2 ^ (24 + (u + 1))) (toR (u + 1) l') r := by
    unfold ser1 toR; rw [m]; push_cast; ring
  rw [e, a', b']; linarith

/-! ### Pairs: what part C proves -/
/-- one corner, `z` between the nodes `z0 / 2^28`, `z1 / 2^28` -/
def OneHyp (z0 z1 : ℕ) (p0 p1 : ℝ) (l0 l1 : List (ℕ × ℕ × ℝ)) : Prop := ∀ z ∈ Icc ((z0 : ℝ) / 2 ^ 28) ((z1 : ℝ) / 2 ^ 28), ∀ r φ : ℝ, 56 < r → 0 ≤ φ → φ ≤ Real.pi →
  v3 r z φ ≤ lin ((z0 : ℝ) / 2 ^ 28) ((z1 : ℝ) / 2 ^ 28) (ser2 p0 l0 r φ) (ser2 p1 l1 r φ) z
/-- all three corners -/
def TwoHyp (z0 z1 : ℕ) (p0 p1 : ℝ) (l0 l1 : List (ℕ × ℕ × ℝ)) : Prop := ∀ z ∈ Icc ((z0 : ℝ) / 2 ^ 28) ((z1 : ℝ) / 2 ^ 28), ∀ r φ : ℝ, 56 < r → 0 ≤ φ → φ ≤ Real.pi →
  v3 r z φ + v3 (opp r z φ) z (FarR.ang (opp r z φ) z r) + v3 r (opp r z φ) (FarR.ang r (opp r z φ) z) ≤ lin ((z0 : ℝ) / 2 ^ 28) ((z1 : ℝ) / 2 ^ 28) (ser2 p0 l0 r φ) (ser2 p1 l1 r φ) z
/-- the cells `(i, z0, z1, t)` fit to the bounds `ts` of the nodes -/
def cellsOK (n : ℕ) (ts : List ℤ) (l : List (ℕ × ℕ × ℕ × ℤ)) : Bool := l.all fun C => decide (C.1 + 1 < n) && decide (0 < C.2.1) && decide (C.2.1 < C.2.2.1) && decide (C.2.2.1 ≤ 2 ^ 30) && decide (ts.getD C.1 0 ≤ C.2.2.2) && decide (ts.getD (C.1 + 1) 0 ≤ C.2.2.2)

section pairs
variable {u : ℕ} {c0 : ℤ} {l : List (ℕ × ℤ)} {NM : ℕ} {Ns : List ℕ} {p : List ℤ} {A : Array (Array ℤ)} {cl : List (ℕ × ℕ × ℕ × ℤ)} {ts : List ℤ}

theorem le16 {a b : ℤ} (h : a ≤ b) : (a : ℝ) / 2 ^ 16 ≤ b / 2 ^ 16 := div_le_div_of_nonneg_right (Int.cast_le.2 h) (by positivity)

/-- **the field `pair`**: blocks `bl` from 56 on, then the tail -/
theorem pair_field (hS : ∀ r, 0 < r → s3 r ≤ ser1 (c0 / 2 ^ (24 + u)) (toR u l) r) (hs : shs l = true) (hP : prOK NM Ns p A = true) (hc : cellsOK A.size ts cl = true)
    (hC : ∀ C ∈ cl, OneHyp C.2.1 C.2.2.1 ((p.getD C.1 0 : ℤ) / 2 ^ 24) ((p.getD (C.1 + 1) 0 : ℤ) / 2 ^ 24) (serA NM Ns A[C.1]!) (serA NM Ns A[C.1 + 1]!))
    {e1 j1 : ℕ} {bl : List (ℕ × ℕ × ℕ)} (hch : chain e1 j1 0 56 bl = true) (hb : ∀ b ∈ bl, blkP (mkPr NM Ns p A) (onOf u c0 l) 0 0 ts b.1 b.2.1 b.2.2 = true) (ht : tailP (mkPr NM Ns p A) (onOf u c0 l) 1 ts e1 j1 = true) :
    ∀ C ∈ cl, ∀ z : ℝ, InCell C.2 z → ∀ r θ : ℝ, 56 < r → s3 r + v3 r z θ ≤ C.2.2.2 / 2 ^ 16 := by
  intro C hCl z hz r θ hr
  obtain ⟨⟨⟨⟨⟨c1, -⟩, c2⟩, -⟩, c4⟩, c5⟩ : ((((C.1 + 1 < A.size ∧ 0 < C.2.1) ∧ C.2.1 < C.2.2.1) ∧ C.2.2.1 ≤ 2 ^ 30) ∧ ts.getD C.1 0 ≤ C.2.2.2) ∧ ts.getD (C.1 + 1) 0 ≤ C.2.2.2 := by
    have := List.all_eq_true.1 hc C hCl; simpa only [Bool.and_eq_true, decide_eq_true_eq] using this
  obtain ⟨hR, hE, -⟩ := mkPr_ok hP
  have hO := onOf_ok (u := u) (c0 := c0) hs
  rw [v3_congr (θ' := Real.arccos (Real.cos θ)) (Real.cos_arccos (Real.neg_one_le_cos θ) (Real.cos_le_one θ)).symm]
  set φ := Real.arccos (Real.cos θ)
  have f0 : 0 ≤ φ := Real.arccos_nonneg _
  have f1 : φ ≤ Real.pi := Real.arccos_le_pi _
  have zlt : (C.2.1 : ℝ) / 2 ^ 28 < (C.2.2.1 : ℝ) / 2 ^ 28 := div_lt_div_of_pos_right (Nat.cast_lt.2 c2) (by positivity)
  have a := (hS r (by linarith)).trans (rnd_ok (shs_N4 hs) (by linarith))
  have b := hC C hCl z hz r φ hr f0 f1
  have nd : ∀ i < A.size, ser1 (rnd0 u c0 l / 2 ^ 24) (toR1 (rnd u l)) r + ser2 ((p.getD i 0 : ℤ) / 2 ^ 24) (serA NM Ns A[i]!) r φ ≤ (ts.getD i 0 : ℤ) / 2 ^ 16 := fun i hi => by
    rw [← L2_mkPr NM Ns p A i]
    refine cover (Q := fun r => ser1 (rnd0 u c0 l / 2 ^ 24) (toR1 (rnd u l)) r + ser2 ((p.getD i 0 : ℤ) / 2 ^ 24) (L2 (mkPr NM Ns p A) (fun s m z => (A[z]!)[s * (NM + 1) + m]!) i) r φ ≤ (ts.getD i 0 : ℤ) / 2 ^ 16)
      (fun r hr => (tailP_sound hO hR hE ht (z := i) hi hr hr).1 rfl) bl 0 56 hch (fun b hb' r hr => ?_) r (by push_cast; linarith)
    have := blkP_sound hO hR (by norm_num) (hb b hb') (z := i) hi (φ := φ) (by unfold ph; simpa using f0) f1 hr
    push_cast at this ⊢; linarith
  have n0 := (nd C.1 (by omega)).trans (le16 c4)
  have n1 := (nd (C.1 + 1) c1).trans (le16 c5)
  have := lin_le hz zlt (le_sub_iff_add_le'.2 n0) (le_sub_iff_add_le'.2 n1)
  linarith

/-- the sides `x ≥ y`, `z` as distance and angle -/
theorem two_red {x y z : ℝ} (hy : 56 < y) (hyx : y ≤ x) (hx : x ≤ y + z) (z0 : 0 < z) (z4 : z ≤ 4) :
    ph 248 ≤ FarR.ang y z x ∧ FarR.ang y z x ≤ Real.pi ∧ opp y z (FarR.ang y z x) = x := by
  have y0 : 0 < y := by linarith
  have e : PartB.cosl y z x = (y ^ 2 + z ^ 2 - x ^ 2) / (2 * y * z) := rfl
  have d : 0 < 2 * y * z := by positivity
  have l : -1 ≤ PartB.cosl y z x := by rw [e, le_div_iff₀ d]; nlinarith
  have h : PartB.cosl y z x ≤ z / (2 * y) := by rw [e, div_le_div_iff₀ d (by positivity)]; nlinarith [mul_nonneg (by positivity : 0 ≤ 2 * y) (by nlinarith : 0 ≤ x ^ 2 - y ^ 2)]
  have h2 : PartB.cosl y z x ≤ 1 / 28 := h.trans (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
  refine ⟨?_, Real.arccos_le_pi _, ?_⟩
  · have c : 1 / 28 ≤ Real.cos (ph 248) := by
      have e : ph 248 = Real.pi / 2 - Real.pi / 64 := by unfold ph; push_cast; ring
      rw [e, Real.cos_pi_div_two_sub]
      have p1 := Real.pi_gt_d2; have p2 := Real.pi_lt_d2
      have := Real.sin_gt_sub_cube (x := Real.pi / 64) (by positivity)
      have q : (Real.pi / 64) ^ 3 ≤ (1 / 20) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
      norm_num at q; linarith
    have g : ph 248 = Real.arccos (Real.cos (ph 248)) := (Real.arccos_cos (by unfold ph; positivity) (by unfold ph; push_cast; linarith [Real.pi_pos])).symm
    rw [g]; exact Real.arccos_le_arccos (h2.trans c)
  · unfold opp FarR.ang; rw [Real.cos_arccos l (by linarith), e]
    have : y ^ 2 + z ^ 2 - 2 * y * z * ((y ^ 2 + z ^ 2 - x ^ 2) / (2 * y * z)) = x ^ 2 := by field_simp; ring
    rw [this, Real.sqrt_sq (by linarith)]

/-- **the field `two`**: joint blocks `bJ` (`(e, j, n)`, depth `f`, table `2^-g`) from 56 to `j2 / 2^e2`, blocks `bS` with a separate bound of the farther partner (`(sb, e, j, n)`), then the tail -/
theorem two_field (hS : ∀ r, 0 < r → s3 r ≤ ser1 (c0 / 2 ^ (24 + u)) (toR u l) r) (hs : shs l = true) (hP : prOK NM Ns p A = true) (hc : cellsOK A.size ts cl = true)
    (hC : ∀ C ∈ cl, TwoHyp C.2.1 C.2.2.1 ((p.getD C.1 0 : ℤ) / 2 ^ 24) ((p.getD (C.1 + 1) 0 : ℤ) / 2 ^ 24) (serA NM Ns A[C.1]!) (serA NM Ns A[C.1 + 1]!))
    {f g e2 j2 e1 j1 : ℕ} {bJ : List (ℕ × ℕ × ℕ)} {bS : List (ℤ × ℕ × ℕ × ℕ)} (h1 : chain e2 j2 0 56 bJ = true) (h2 : chain e1 j1 e2 j2 (bS.map Prod.snd) = true)
    (hJ : ∀ b ∈ bJ, blkJ (mkPr NM Ns p A) (onOf u c0 l) cl b.1 f g b.2.1 b.2.2 = true)
    (hB : ∀ b ∈ bS, blkP (mkPr NM Ns p A) (onOf u c0 l) 248 b.1 ts b.2.1 b.2.2.1 b.2.2.2 = true)
    (hsb : ∀ b ∈ bS, ∀ r : ℝ, (b.2.2.1 : ℝ) / 2 ^ b.2.1 ≤ r → ser1 (rnd0 u c0 l / 2 ^ 24) (toR1 (rnd u l)) r ≤ b.1 / 2 ^ 16)
    (ht : tailP (mkPr NM Ns p A) (onOf u c0 l) 2 ts e1 j1 = true) :
    ∀ C ∈ cl, ∀ z : ℝ, InCell C.2 z → ∀ x y : ℝ, 56 < y → y ≤ x → x ≤ y + z →
      s3 x + s3 y + v3 x z (FarR.ang x z y) + v3 y z (FarR.ang y z x) + v3 x y (FarR.ang x y z) ≤ C.2.2.2 / 2 ^ 16 := by
  intro C hCl z hz x y hy hyx hx
  obtain ⟨⟨⟨⟨⟨c1, c0'⟩, c2⟩, c3⟩, c4⟩, c5⟩ : ((((C.1 + 1 < A.size ∧ 0 < C.2.1) ∧ C.2.1 < C.2.2.1) ∧ C.2.2.1 ≤ 2 ^ 30) ∧ ts.getD C.1 0 ≤ C.2.2.2) ∧ ts.getD (C.1 + 1) 0 ≤ C.2.2.2 := by
    have := List.all_eq_true.1 hc C hCl; simpa only [Bool.and_eq_true, decide_eq_true_eq] using this
  obtain ⟨hR, hE, -⟩ := mkPr_ok hP
  have hO := onOf_ok (u := u) (c0 := c0) hs
  have zlt : (C.2.1 : ℝ) / 2 ^ 28 < (C.2.2.1 : ℝ) / 2 ^ 28 := div_lt_div_of_pos_right (Nat.cast_lt.2 c2) (by positivity)
  have z0 : 0 < z := lt_of_lt_of_le (div_pos (Nat.cast_pos.2 c0') (by positivity)) hz.1
  have z4 : z ≤ 4 := hz.2.trans (by
    rw [div_le_iff₀ (by positivity)]; have : (C.2.2.1 : ℝ) ≤ 2 ^ 30 := by exact_mod_cast c3
    linarith)
  obtain ⟨f0, f1, fx⟩ := two_red hy hyx hx z0 z4
  set φ := FarR.ang y z x with hφ
  have b := hC C hCl z hz y φ hy ((by unfold ph; positivity : 0 ≤ ph 248).trans f0) f1
  have key : ∀ r, 56 ≤ r → r ≤ opp r z φ → ser1 (rnd0 u c0 l / 2 ^ 24) (toR1 (rnd u l)) r + ser1 (rnd0 u c0 l / 2 ^ 24) (toR1 (rnd u l)) (opp r z φ) +
      lin ((C.2.1 : ℝ) / 2 ^ 28) ((C.2.2.1 : ℝ) / 2 ^ 28) (ser2 ((p.getD C.1 0 : ℤ) / 2 ^ 24) (serA NM Ns A[C.1]!) r φ) (ser2 ((p.getD (C.1 + 1) 0 : ℤ) / 2 ^ 24) (serA NM Ns A[C.1 + 1]!) r φ) z ≤ C.2.2.2 / 2 ^ 16 := by
    intro r hr
    rw [← L2_mkPr NM Ns p A C.1, ← L2_mkPr NM Ns p A (C.1 + 1)]
    set S := ser1 (rnd0 u c0 l / 2 ^ 24) (toR1 (rnd u l)) with hSd
    set Pi := fun i r => ser2 ((p.getD i 0 : ℤ) / 2 ^ 24) (L2 (mkPr NM Ns p A) (fun s m z => (A[z]!)[s * (NM + 1) + m]!) i) r φ with hPi
    refine cover (Q := fun r => r ≤ opp r z φ → S r + S (opp r z φ) + lin ((C.2.1 : ℝ) / 2 ^ 28) ((C.2.2.1 : ℝ) / 2 ^ 28) (Pi C.1 r) (Pi (C.1 + 1) r) z ≤ C.2.2.2 / 2 ^ 16) (e1 := e2) (j1 := j2) ?_ bJ 0 56 h1
      (fun b hb r hr _ => blkJ_sound hO hR (hJ b hb) hCl f0 f1 hz hr) r (by push_cast; linarith)
    refine cover (e1 := e1) (j1 := j1) ?_ _ e2 j2 h2 ?_
    · intro r hr ho
      have a0 := ((tailP_sound hO hR hE ht (z := C.1) (φ := φ) (show C.1 < A.size by omega) hr (hr.trans ho)).2 rfl).trans (le16 c4)
      have a1 := ((tailP_sound hO hR hE ht (z := C.1 + 1) (φ := φ) c1 hr (hr.trans ho)).2 rfl).trans (le16 c5)
      have := lin_le hz zlt (u := Pi C.1 r) (v := Pi (C.1 + 1) r) (c := C.2.2.2 / 2 ^ 16 - S r - S (opp r z φ)) (by simp only [hPi, hSd]; linarith) (by simp only [hPi, hSd]; linarith)
      linarith
    · intro b hb r hr ho
      obtain ⟨B, hB', rfl⟩ := List.mem_map.1 hb
      have a0 := (blkP_sound hO hR (by norm_num) (hB B hB') (z := C.1) (show C.1 < A.size by omega) f0 f1 hr).trans (le16 c4)
      have a1 := (blkP_sound hO hR (by norm_num) (hB B hB') (z := C.1 + 1) c1 f0 f1 hr).trans (le16 c5)
      have a2 : S (opp r z φ) ≤ B.1 / 2 ^ 16 := hsb B hB' _ (hr.1.trans ho)
      have := lin_le hz zlt (u := Pi C.1 r) (v := Pi (C.1 + 1) r) (c := C.2.2.2 / 2 ^ 16 - S r - B.1 / 2 ^ 16) (by simp only [hPi, hSd]; linarith) (by simp only [hPi, hSd]; linarith)
      linarith
  have k := key y hy.le (by rw [fx]; exact hyx)
  rw [fx] at b k
  have s1 := (hS x (by linarith)).trans (rnd_ok (shs_N4 hs) (by linarith))
  have s2 := (hS y (by linarith)).trans (rnd_ok (shs_N4 hs) (by linarith))
  have e1 : v3 y x (FarR.ang y x z) = v3 x y (FarR.ang x y z) := by
    rw [v3_swap]; unfold FarR.ang; rw [PartB.cosl_comm]
  rw [e1] at b
  linarith
end pairs

/-! ### Assembly -/
/-- the checks of a one-partner series from 56 on: shells, chain, blocks, tail -/
def oneOK (u : ℕ) (c0 : ℤ) (l : List (ℕ × ℤ)) (t : ℤ) (bl : List (ℕ × ℕ × ℕ)) (e1 j1 : ℕ) : Prop :=
  shs l = true ∧ chain e1 j1 0 56 bl = true ∧ (∀ b ∈ bl, blkO (onOf u c0 l) t b.1 b.2.1 b.2.2 = true) ∧ tailO (onOf u c0 l) t e1 j1 = true
theorem one_of_ok {f : ℝ → ℝ} {u : ℕ} {c0 : ℤ} {l : List (ℕ × ℤ)} (hf : ∀ r, 0 < r → f r ≤ ser1 (c0 / 2 ^ (24 + u)) (toR u l) r) {t : ℤ} {bl : List (ℕ × ℕ × ℕ)} {e1 j1 : ℕ} (h : oneOK u c0 l t bl e1 j1) :
    ∀ r : ℝ, 56 < r → f r ≤ t / 2 ^ 16 := fun r hr => one_field hf h.1 (e0 := 0) (j0 := 56) (by norm_num) h.2.1 h.2.2.1 h.2.2.2 (by push_cast; linarith)

/-- **the far bounds** from the series of part B (`l`, `l'`: the same shells), the checks of the four one-partner series, and the fields `pair`, `two` cell by cell -/
theorem far_bounds {u : ℕ} {c0 d0 : ℤ} {l l' : List (ℕ × ℤ)} (hN : l.map Prod.fst = l'.map Prod.fst)
    (hS : ∀ r, 0 < r → s3 r ≤ ser1 (c0 / 2 ^ (24 + u)) (toR u l) r) (hB : ∀ r, 0 < r → nb r ≤ ser1 (d0 / 2 ^ (24 + u)) (toR u l') r)
    {t1 t2 t3 B : ℤ} {E J : List (ℕ × ℕ × ℤ)} {b1 b2 b3 b4 : List (ℕ × ℕ × ℕ)} {e1 j1 e2 j2 e3 j3 e4 j4 : ℕ}
    (h1 : oneOK u c0 l t1 b1 e1 j1) (h2 : oneOK (u + 1) (2 * c0 + 1 * d0) (mix 2 1 l l') t2 b2 e2 j2) (h3 : oneOK u (1 * c0 + 1 * d0) (mix 1 1 l l') t3 b3 e3 j3) (h4 : oneOK u d0 l' B b4 e4 j4)
    (pair : ∀ c ∈ E, ∀ z : ℝ, InCell c z → ∀ r θ : ℝ, 56 < r → s3 r + v3 r z θ ≤ c.2.2 / 2 ^ 16)
    (two : ∀ c ∈ J, ∀ z : ℝ, InCell c z → ∀ x y : ℝ, 56 < y → y ≤ x → x ≤ y + z →
      s3 x + s3 y + v3 x z (FarR.ang x z y) + v3 y z (FarR.ang y z x) + v3 x y (FarR.ang x y z) ≤ c.2.2 / 2 ^ 16) : FarBounds t1 t2 t3 B E J :=
  ⟨one_of_ok hS h1, one_of_ok (mix_two hN hS hB) h2, one_of_ok (mix_one hN hS hB) h3, one_of_ok hB h4, pair, two⟩
end SigmaFifteen.Bes
