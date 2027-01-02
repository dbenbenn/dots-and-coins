import Solutions.Sigma14.PartB16
/-! Part B17: soundness of the checker of a box and of a row of boxes. -/
namespace SigmaFourteen.PartB
open Finset

/-- coefficient functions of the four corners of the cell `i, j` -/
def corn (Mi : ℕ → ℕ → ℕ → ℤ) (i j s : ℕ) : ℕ → ℤ := Mi (i + s % 2) (j + s / 2)

/-- length of the node interval `i` -/
def len (NF : TabF) (i : ℕ) : ℕ := NF (i + 1) - NF i

/-- what the tables have to satisfy; `NI` intervals -/
structure Tabs (TG WF RF NF CF SF BF PF : TabF) (NI : ℕ) (Mi : ℕ → ℕ → ℕ → ℤ) (s b : ℕ → ℝ → ℝ) : Prop where
  nod : ∀ i < NI, NF i < NF (i + 1) ∧ NF (i + 1) - NF i ≤ 1482910
  W : ∀ i ≤ NI, ∀ j ≤ NI, j ≤ i + 1 → WOK (wd WF i j) (Mi i j)
  R : ∀ i ≤ NI, ∀ j ≤ NI, j ≤ i + 1 → ∃ r, ROK (Nat.land (rw RF i j) m1680) r ∧ CapB (Mi i j) r
  mb : ∀ i < NI, ∀ j ≤ i, ∀ s < 4, MB (corn Mi i j s) (dg80 (rw RF i j) 1680) (Nat.land (rw RF i j >>> 1760) 0xffffffffffffffffffff)
  T : ∀ g ≤ 512, ∃ t cb sg, TRow (TG g) t cb sg
  side : ∀ i < NI, Side (SF i) (BF i) (PF i) (CF i) (len NF i) (s i) (b i)
  cf : ∀ i < NI, CF i < 8192

/-- the angular term -/
noncomputable def angf (Mi : ℕ → ℕ → ℕ → ℤ) (NF : TabF) (i j : ℕ) (α β u : ℝ) : ℝ :=
  156 / ((2 * len NF i : ℕ) * (2 * len NF j : ℕ)) * bil (corn Mi i j) (2 * len NF i : ℕ) (2 * len NF j : ℕ) α β u

section
variable {TG WF RF NF CF SF BF PF : TabF} {NI : ℕ} {Mi : ℕ → ℕ → ℕ → ℤ} {s b : ℕ → ℝ → ℝ} (T : Tabs TG WF RF NF CF SF BF PF NI Mi s b)
include T

theorem prF_good {i j : ℕ} (hi : i < NI) (hj : j ≤ i) : PGood (prF TG WF RF NF i j) (NF i) (2 * len NF i) (NF j) (2 * len NF j) (angf Mi NF i j) := by
  intro h a b Hx Hy W Hw k hF ha hb
  have hj' : j < NI := by omega
  obtain ⟨n1, n2⟩ := T.nod i hi
  obtain ⟨n3, n4⟩ := T.nod j hj'
  have l1 : 0 < len NF i := by unfold len; omega
  have l2 : 0 < len NF j := by unfold len; omega
  have l1' : len NF i ≤ 1482910 := n2
  have l2' : len NF j ≤ 1482910 := n4
  obtain ⟨a', ea⟩ : ∃ a', a' = 2 * len NF i - a := ⟨_, rfl⟩
  obtain ⟨b', eb⟩ : ∃ b', b' = 2 * len NF j - b := ⟨_, rfl⟩
  have sa : a + a' = 2 * len NF i := by omega
  have sb : b + b' = 2 * len NF j := by omega
  have hN0 : 0 < (2 * len NF i) * (2 * len NF j) := by positivity
  have sa' : ((2 * len NF i : ℕ) : ℝ) = a + a' := by exact_mod_cast sa.symm
  have sb' : ((2 * len NF j : ℕ) : ℝ) = b + b' := by exact_mod_cast sb.symm
  have W0 : WOK (wd WF i j) (corn Mi i j 0) := T.W i (by omega) j (by omega) (by omega)
  have W1 : WOK (wd WF (i + 1) j) (corn Mi i j 1) := T.W (i + 1) (by omega) j (by omega) (by omega)
  have W2 : WOK (wd WF i (j + 1)) (corn Mi i j 2) := T.W i (by omega) (j + 1) (by omega) (by omega)
  have W3 : WOK (wd WF (i + 1) (j + 1)) (corn Mi i j 3) := T.W (i + 1) (by omega) (j + 1) (by omega) (by omega)
  unfold prF pr pr2 at hF
  cases hbit : Nat.beq (Nat.land h 1) 1
  · rw [hbit] at hF
    obtain ⟨hc, hF⟩ := and'_iff.1 hF
    obtain ⟨r0, R0, C0⟩ := T.R i (by omega) j (by omega) (by omega)
    obtain ⟨r1, R1, C1⟩ := T.R (i + 1) (by omega) j (by omega) (by omega)
    obtain ⟨r2, R2, C2⟩ := T.R i (by omega) (j + 1) (by omega) (by omega)
    obtain ⟨r3, R3, C3⟩ := T.R (i + 1) (by omega) (j + 1) (by omega) (by omega)
    have hq : Nat.shiftRight h 1 < 21 := by
      by_contra hq
      unfold capok at hc
      have e1 : Nat.beq (Nat.shiftRight h 1) 0 = false := by
        cases e : Nat.beq (Nat.shiftRight h 1) 0
        · rfl
        · have := Nat.eq_of_beq_eq_true e; omega
      have e2 : Nat.ble (Nat.shiftRight h 1) 10 = false := by
        cases e : Nat.ble (Nat.shiftRight h 1) 10
        · rfl
        · have := Nat.le_of_ble_eq_true e; omega
      rw [e1, e2] at hc
      have h20 : Nat.shiftRight h 1 ≤ 20 := Nat.le_of_ble_eq_true (and'_iff.1 hc).1
      omega
    obtain ⟨c, x, y, w, hk, H⟩ := cap_sound (M := corn Mi i j) (r := fun s => match s with | 0 => r0 | 1 => r1 | 2 => r2 | _ => r3)
      (a' := a') (b' := b') (N := (2 * len NF i) * (2 * len NF j)) (by rw [ea, eb]; exact hF) R0 R1 R2 R3 (by
        intro s hs; interval_cases s
        exacts [C0, C1, C2, C3]) (by omega) (by omega) (by rw [sa, sb]) hN0 hq
    refine ⟨c, x, y, w, hk, fun px py pw ξ η ζ u hξ hη hζ X0 Y0 Wn hu hu1 x0 x1 y0 y1 => ?_⟩
    have hx' := abs_le.1 hξ; have hy' := abs_le.1 hη; have hw' := abs_le.1 hζ
    have low : ∀ (A B : ℕ) (t : ℝ), 0 ≤ (A:ℝ) + t → -(B:ℝ) ≤ t → ((A - B : ℕ) : ℝ) ≤ A + t := by
      intro A B t h0 h1
      rcases Nat.le_total B A with g | g
      · rw [Nat.cast_sub g]; linarith
      · rw [Nat.sub_eq_zero_of_le g]; simpa using h0
    obtain ⟨-, hin⟩ := capok_sound hc (x := 2 * NF i + a + ξ) (y := 2 * NF j + b + η) (w := W + ζ) (u := u) X0 Y0
      (by have := low (2 * NF i + a) Hx ξ (by push_cast; linarith) (by linarith [hx'.1]); push_cast at this; exact this) (by
        change _ ≤ ((2 * NF i + a + Hx : ℕ) : ℝ); push_cast; linarith [hx'.2])
      (by have := low (2 * NF j + b) Hy η (by push_cast; linarith) (by linarith [hy'.1]); push_cast at this; exact this) (by
        change _ ≤ ((2 * NF j + b + Hy : ℕ) : ℝ); push_cast; linarith [hy'.2])
      (low W Hw ζ Wn (by linarith [hw'.1])) (by change _ ≤ ((W + Hw : ℕ) : ℝ); push_cast; linarith [hw'.2]) hu
    have := H px py pw hξ hη hζ hu1 hin x0 (by linarith) y0 (by linarith)
    unfold angf
    rw [sa', sb']
    push_cast [sa', sb'] at this ⊢
    have e3 : (2 * len NF i : ℝ) = a + a' := by exact_mod_cast sa.symm
    have e4 : (2 * len NF j : ℝ) = b + b' := by exact_mod_cast sb.symm
    try rw [e3, e4] at this
    exact this
  · rw [hbit] at hF
    obtain ⟨hg, hF⟩ := and'_iff.1 hF
    obtain ⟨t, cb, sg, hT⟩ := T.T _ (Nat.le_of_ble_eq_true hg)
    obtain ⟨c, x, y, w, hk, H⟩ := tay_sound (M := corn Mi i j) (a' := a') (b' := b') (N := (2 * len NF i) * (2 * len NF j)) (by rw [ea, eb]; exact hF)
      W0 W1 W2 W3 (T.mb i hi j hj) hT (by omega) (by omega) (by rw [sa, sb]) hN0
    refine ⟨c, x, y, w, hk, fun px py pw ξ η ζ u hξ hη hζ _ _ _ hu hu1 x0 x1 y0 y1 => ?_⟩
    have := H px py pw hξ hη hζ (u := u) (by push_cast; exact hu) hu1 x0 (by linarith) y0 (by linarith)
    unfold angf
    rw [sa', sb']
    push_cast at this ⊢
    have e3 : (2 * len NF i : ℝ) = a + a' := by exact_mod_cast sa.symm
    have e4 : (2 * len NF j : ℝ) = b + b' := by exact_mod_cast sb.symm
    try rw [e3, e4] at this
    exact this

/-- the total at the offsets `τ` in the intervals `i j k` -/
noncomputable def TotI (NF : TabF) (Mi : ℕ → ℕ → ℕ → ℤ) (s b : ℕ → ℝ → ℝ) (KC i j k : ℕ) (τ0 τ1 τ2 : ℝ) : ℝ :=
  Tot KC (angf Mi NF j k) (angf Mi NF i k) (angf Mi NF i j) (s i) (b i) (s j) (b j) (s k) (b k) (NF i) (NF j) (NF k) τ0 τ1 τ2

/-- the box contains no triangle with a nonnegative total -/
def Claim (NF PF : TabF) (Mi : ℕ → ℕ → ℕ → ℤ) (s b : ℕ → ℝ → ℝ) (KC i j k z0 n0 z1 n1 z2 n2 : ℕ) : Prop :=
  ∀ τ0 τ1 τ2 : ℝ, InPc (PF i) z0 n0 τ0 → InPc (PF j) z1 n1 τ1 → InPc (PF k) z2 n2 τ2 → 0 < NF k + τ2 → NF k + τ2 ≤ NF j + τ1 →
    NF j + τ1 ≤ NF i + τ0 → NF i + τ0 ≤ (NF j + τ1) + (NF k + τ2) → TotI NF Mi s b KC i j k τ0 τ1 τ2 < 0

theorem claim_empt {KC i j k z0 n0 z1 n1 z2 n2 : ℕ} (hi : i < NI) (hj : j ≤ i) (hk : k ≤ j) (e0 : z0 + n0 ≤ CF i) (e1 : z1 + n1 ≤ CF j) (e2 : z2 + n2 ≤ CF k)
    (h : empt (NF i) (NF j) (NF k) n0 n1 n2 (sub (PF i) z0 n0) (sub (PF j) z1 n1) (sub (PF k) z2 n2) = true) :
    Claim NF PF Mi s b KC i j k z0 n0 z1 n1 z2 n2 := by
  intro τ0 τ1 τ2 i0 i1 i2 p2 o1 o2 tr
  exfalso
  obtain ⟨-, a0, c0, -⟩ := pc_range (T.side i hi) e0 i0
  obtain ⟨-, a1, c1, -⟩ := pc_range (T.side j (by omega)) e1 i1
  obtain ⟨-, a2, c2, -⟩ := pc_range (T.side k (by omega)) e2 i2
  rcases or'_iff.1 h with h | h
  · have h : NF i + qhi (sub (PF i) z0 n0) n0 ≤ NF j + qlo (sub (PF j) z1 n1) := Nat.le_of_ble_eq_true h
    have h' : (NF i + qhi (sub (PF i) z0 n0) n0 : ℝ) ≤ NF j + qlo (sub (PF j) z1 n1) := by exact_mod_cast h
    linarith
  rcases or'_iff.1 h with h | h
  · have h : NF j + qhi (sub (PF j) z1 n1) n1 ≤ NF k + qlo (sub (PF k) z2 n2) := Nat.le_of_ble_eq_true h
    have h' : (NF j + qhi (sub (PF j) z1 n1) n1 : ℝ) ≤ NF k + qlo (sub (PF k) z2 n2) := by exact_mod_cast h
    linarith
  · have h : NF j + qhi (sub (PF j) z1 n1) n1 + (NF k + qhi (sub (PF k) z2 n2) n2) ≤ NF i + qlo (sub (PF i) z0 n0) := Nat.le_of_ble_eq_true h
    have h' : (NF j + qhi (sub (PF j) z1 n1) n1 + (NF k + qhi (sub (PF k) z2 n2) n2) : ℝ) ≤ NF i + qlo (sub (PF i) z0 n0) := by exact_mod_cast h
    linarith

omit T in
theorem InPc_split {P z n o : ℕ} {τ : ℝ} (h : InPc P z n τ) (ho : o < n) : InPc P z o τ ∨ InPc P (z + o) (n - o) τ := by
  obtain ⟨p, h1, h2, h3⟩ := h
  rcases Nat.lt_or_ge p (z + o) with g | g
  · exact Or.inl ⟨p, h1, g, h3⟩
  · exact Or.inr ⟨p, g, by omega, h3⟩

theorem chk_sound {KC AS KT i j k : ℕ} (hi : i < NI) (hj : j ≤ i) (hk : k ≤ j)
    (hA : ∀ q z0 n0 z1 n1 z2 n2, asm AS KT z0 n0 z1 n1 z2 n2 q = true → z0 + n0 ≤ CF i → z1 + n1 ≤ CF j → z2 + n2 ≤ CF k → Claim NF PF Mi s b KC i j k z0 n0 z1 n1 z2 n2) :
    ∀ n h z0 n0 z1 n1 z2 n2, chk (prF TG WF RF NF j k) (prF TG WF RF NF i k) (prF TG WF RF NF i j) KC (SF i) (BF i) (PF i) (NF i) (SF j) (BF j) (PF j) (NF j)
      (SF k) (BF k) (PF k) (NF k) AS KT n h z0 n0 z1 n1 z2 n2 = true → z0 + n0 ≤ CF i → z1 + n1 ≤ CF j → z2 + n2 ≤ CF k →
      Claim NF PF Mi s b KC i j k z0 n0 z1 n1 z2 n2 := by
  intro n
  induction n with
  | zero => intro h z0 n0 z1 n1 z2 n2 hh; cases hh
  | succ n ih =>
    intro h z0 n0 z1 n1 z2 n2 hh e0 e1 e2
    change node _ _ _ KC _ _ _ _ _ _ _ _ _ _ _ _ AS KT _ (Nat.shiftRight h 3) z0 n0 z1 n1 z2 n2 (Nat.land h 7) = true at hh
    generalize Nat.shiftRight h 3 = g at hh
    generalize Nat.land h 7 = tag at hh
    unfold node at hh
    cases t0 : Nat.beq tag 0
    · rw [t0] at hh
      cases t3 : Nat.ble tag 3
      · rw [t3] at hh
        cases t4 : Nat.beq tag 4
        · rw [t4] at hh; exact hA _ _ _ _ _ _ _ hh e0 e1 e2
        · rw [t4] at hh; exact claim_empt T hi hj hk e0 e1 e2 hh
      · rw [t3] at hh
        have hh : cut1 _ z0 n0 z1 n1 z2 n2 tag g _ = true := hh
        unfold cut1 cut at hh
        generalize Nat.land (Nat.shiftRight g 41) _ = g1 at hh
        generalize Nat.shiftRight (Nat.shiftRight g 41) _ = g2 at hh
        generalize Nat.land g 8191 = o at hh
        cases t1 : Nat.beq tag 1
        · rw [t1] at hh
          cases t2 : Nat.beq tag 2
          · rw [t2] at hh
            obtain ⟨ho, hh⟩ := and'_iff.1 hh
            obtain ⟨h1, h2⟩ := and'_iff.1 hh
            have ho : o < n2 := Nat.le_of_ble_eq_true ho
            have c1 := ih _ _ _ _ _ _ _ h1 e0 e1 (by omega)
            have c2 := ih _ _ _ _ _ _ _ h2 e0 e1 (by change z2 + o + (n2 - o) ≤ _; omega)
            intro τ0 τ1 τ2 i0 i1 i2
            rcases InPc_split i2 ho with i2 | i2
            · exact c1 τ0 τ1 τ2 i0 i1 i2
            · exact c2 τ0 τ1 τ2 i0 i1 i2
          · rw [t2] at hh
            obtain ⟨ho, hh⟩ := and'_iff.1 hh
            obtain ⟨h1, h2⟩ := and'_iff.1 hh
            have ho : o < n1 := Nat.le_of_ble_eq_true ho
            have c1 := ih _ _ _ _ _ _ _ h1 e0 (by omega) e2
            have c2 := ih _ _ _ _ _ _ _ h2 e0 (by change z1 + o + (n1 - o) ≤ _; omega) e2
            intro τ0 τ1 τ2 i0 i1 i2
            rcases InPc_split i1 ho with i1 | i1
            · exact c1 τ0 τ1 τ2 i0 i1 i2
            · exact c2 τ0 τ1 τ2 i0 i1 i2
        · rw [t1] at hh
          obtain ⟨ho, hh⟩ := and'_iff.1 hh
          obtain ⟨h1, h2⟩ := and'_iff.1 hh
          have ho : o < n0 := Nat.le_of_ble_eq_true ho
          have c1 := ih _ _ _ _ _ _ _ h1 (by omega) e1 e2
          have c2 := ih _ _ _ _ _ _ _ h2 (by change z0 + o + (n0 - o) ≤ _; omega) e1 e2
          intro τ0 τ1 τ2 i0 i1 i2
          rcases InPc_split i0 ho with i0 | i0
          · exact c1 τ0 τ1 τ2 i0 i1 i2
          · exact c2 τ0 τ1 τ2 i0 i1 i2
    · rw [t0] at hh
      intro τ0 τ1 τ2 i0 i1 i2 p2 o1 o2 tr
      exact leaf_sound (prF_good T (by omega) hk) (prF_good T hi (by omega)) (prF_good T hi hj) (T.side i hi) (T.side j (by omega)) (T.side k (by omega))
        e0 e1 e2 hh i0 i1 i2 p2 o1 o2 tr
end
end SigmaFourteen.PartB
