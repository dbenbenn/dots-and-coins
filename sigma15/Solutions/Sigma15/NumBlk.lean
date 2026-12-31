import Solutions.Sigma15.NumBlkS
import Solutions.Sigma15.NumGrid
/-!
# The integer checker: soundness of `blockG`
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Num
open MeasureTheory SigmaFourteen Finset Tile Ends Arcs Rule

theorem tabBV_ok {n t : ℕ} (h : tabBV (mkFmtS n 64) t = true) : LaneBd (mkFmtS n 64) t (2 ^ 46) := by
  simp only [tabBV, Bool.and_eq_true, Nat.blt_eq, shl', shr', land', mul', Nat.beq_eq] at h
  obtain ⟨h1, h2⟩ := h
  have h1 : t < 2 ^ (64 * n) := by simpa [mkFmtS, Nat.shiftLeft_eq] using h1
  have hJ : (mkFmtS n 64).J = val 64 n fun _ => 1 := by
    have := val_one_mul 64 n
    simp only [mkFmtS, shl', sub', div', mul', Nat.shiftLeft_eq, one_mul]
    rw [← this, Nat.add_sub_cancel]
    exact Nat.mul_div_cancel _ (by norm_num)
  refine ⟨fun i => t / 2 ^ (64 * i) % 2 ^ 64, val_lanes 64 n t h1, fun i hi => ?_⟩
  have h3 := val_fld (w := 64) (n := n) (o := 46) (k := 18) (by norm_num) (f := fun i => t / 2 ^ (64 * i) % 2 ^ 64) fun i _ => Nat.mod_lt _ (by positivity)
  rw [← val_lanes 64 n t h1] at h3
  have h4 : t / 2 ^ 46 &&& val 64 n (fun _ => 2 ^ 18 - 1) = 0 := by
    have e : val 64 n (fun _ => 2 ^ 18 - 1) = 262143 * (mkFmtS n 64).J := by rw [hJ, val_mul]; exact val_congr fun _ _ => by norm_num
    rw [e]; exact h2
  rw [h4] at h3
  have h5 := val_inj (w := 64) (n := n) (f := fun _ => 0) (g := fun i => t / 2 ^ (64 * i) % 2 ^ 64 / 2 ^ 46 % 2 ^ 18) (fun _ _ => by positivity)
    (fun i _ => (Nat.mod_lt _ (by positivity)).trans (by norm_num)) (by rw [← h3]; simp [val]) i hi
  have : t / 2 ^ (64 * i) % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by positivity)
  dsimp only at h5 ⊢
  omega

/-- lanes of an interpolated table -/
theorem lin2_pk {F : Fmt} {x y M a : ℕ} {f g : ℤ → ℕ} (ha : a ≤ 256) (hx : Pk F x f M) (hy : Pk F y g M) :
    Pk F (lin2 a x y) (fun i => (256 - a) * f i + a * g i) (256 * M) := by
  refine ⟨?_, fun i => by simp only [hx.per, hy.per], fun i => ?_⟩
  · simp only [lin2, add', sub', mul']; rw [hx.eq, hy.eq, val_mul, val_mul, val_add]
  · calc (256 - a) * f i + a * g i ≤ (256 - a) * M + a * M := by gcongr <;> [exact hx.le i; exact hy.le i]
      _ = 256 * M := by rw [← add_mul, Nat.sub_add_cancel ha]

/-- the table `V` as numbers, `2 ^ 16` times the unit of `tabR` -/
def tabW (F : Fmt) (o t : ℕ) (k : ℤ) : ℝ := (2 ^ 16 * (lan F t k * F.T) - o) / (2 ^ 8 * F.n * (F.T : ℝ) ^ 2)

theorem tabW_ip {n o V00 V01 V10 V11 a b : ℕ} (hn : 64 ≤ n) (hn' : n ≤ 1536) (h00 : tabBV (mkFmtS n 64) V00 = true) (h01 : tabBV (mkFmtS n 64) V01 = true)
    (h10 : tabBV (mkFmtS n 64) V10 = true) (h11 : tabBV (mkFmtS n 64) V11 = true) (ha : a ≤ 256) (hb : b ≤ 256) (k : ℤ) :
    tabR (mkFmtS n 64) o (lin2 b (lin2 a V00 V10) (lin2 a V01 V11)) k =
      (1 - a / 256) * (1 - b / 256) * tabW (mkFmtS n 64) o V00 k + (1 - a / 256) * (b / 256) * tabW (mkFmtS n 64) o V01 k +
        a / 256 * (1 - b / 256) * tabW (mkFmtS n 64) o V10 k + a / 256 * (b / 256) * tabW (mkFmtS n 64) o V11 k := by
  have hF := (mkFmtS_ok hn hn').okw.1
  have hT : ((mkFmtS n 64).T : ℝ) ≠ 0 := by rw [(mkFmtS_ok hn hn').okw.2.2]; norm_num
  have key : ∀ {t M : ℕ} {x : ℤ → ℕ}, Pk (mkFmtS n 64) t x M → M < 2 ^ 63 → lan (mkFmtS n 64) t k * (mkFmtS n 64).T = x k := fun h hM => by
    have := h.ln_eq hF hM k
    rw [← this, lan, div_mul_cancel₀ _ hT]; rfl
  obtain ⟨x00, p00⟩ := (tabBV_ok h00).pkS hF
  obtain ⟨x01, p01⟩ := (tabBV_ok h01).pkS hF
  obtain ⟨x10, p10⟩ := (tabBV_ok h10).pkS hF
  obtain ⟨x11, p11⟩ := (tabBV_ok h11).pkS hF
  have p := lin2_pk hb (lin2_pk ha p00 p10) (lin2_pk ha p01 p11)
  unfold tabR tabW
  rw [key p (by norm_num), key p00 (by norm_num), key p01 (by norm_num), key p10 (by norm_num), key p11 (by norm_num)]
  push_cast [Nat.cast_sub ha, Nat.cast_sub hb]
  ring

theorem covB_ok : ∀ (L : List BC) (a : ℕ), covB L a = true → ∀ x : ℝ, a ≤ x → x < 256 ∨ x = 256 ∧ L ≠ [] → ∃ c ∈ L, (c.a : ℝ) ≤ x ∧ (x ≤ c.b ∨ c.b = 256 ∧ x = 256)
  | [], a, h, x, hx, h' => by
      simp only [covB, Nat.ble_eq] at h
      have : (256 : ℝ) ≤ a := by exact_mod_cast h
      rcases h' with h' | h'
      · linarith
      · exact absurd rfl h'.2
  | c :: L, a, h, x, hx, h' => by
      simp only [covB, Bool.and_eq_true, Nat.ble_eq] at h
      have ha : (c.a : ℝ) ≤ a := by exact_mod_cast h.1
      by_cases hb : x ≤ c.b
      · exact ⟨c, by simp, ha.trans hx, .inl hb⟩
      · have hb := not_le.1 hb
        have hL : x = 256 → L ≠ [] := by
          rintro rfl rfl
          have h2 := h.2
          simp only [covB, Nat.ble_eq] at h2
          have : (256 : ℝ) ≤ c.b := by exact_mod_cast h2
          linarith
        obtain ⟨d, hd, e⟩ := covB_ok L c.b h.2 x hb.le (h'.imp id fun q => ⟨q.1, hL q.1⟩)
        exact ⟨d, by simp [hd], e⟩

/-- a distance of the side lies in a cell of the list -/
theorem sideB_ok {R u : ℕ} {L : List BC} (h : sideB R u L = true) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∃ c ∈ L, ∃ p ∈ Set.Icc (0 : ℝ) 1, c.C.rr p = (R + 256 * u * x) / 2 ^ 28 ∧ x = (1 - p) * (c.a / 256) + p * (c.b / 256) := by
  simp only [sideB, Bool.and_eq_true, List.all_eq_true] at h
  have hL : L ≠ [] := by rintro rfl; simp [covB] at h
  obtain ⟨c, hc, h1, h2⟩ := covB_ok L 0 h.1 (256 * x) (by simpa using hx.1) (by
    rcases hx.2.lt_or_eq with h | h
    · left; linarith
    · right; exact ⟨by rw [h]; norm_num, hL⟩)
  have h2 : 256 * x ≤ c.b := h2.elim id fun q => by rw [q.2, q.1]; norm_num
  have h3 := h.2 c hc
  simp only [BC.at, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq, add', mul'] at h3
  obtain ⟨⟨e0, e1⟩, e2⟩ := h3
  have e2 : (0 : ℝ) < c.b - c.a := sub_pos.2 (by exact_mod_cast e2)
  refine ⟨c, hc, (256 * x - c.a) / (c.b - c.a), ⟨div_nonneg (by linarith) e2.le, (div_le_one e2).2 (by linarith)⟩, ?_, ?_⟩
  · unfold Cell.rr Cell.r0 Cell.r1; rw [e0, e1]; push_cast; field_simp; ring
  · field_simp; ring

/-- **The bound of the pair term on a rectangle of distances**, bilinear in the distances, linear between the grid angles -/
def BlockB (g : GridD) (q : ℕ → Quad) (κ : ℝ) (kd ku n o R u S v V00 V01 V10 V11 : ℕ) : Prop :=
  ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 < R + 256 * u * x → 0 < S + 256 * v * y → ∀ γ ∈ Set.Icc (0 : ℝ) 1, ∀ k : ℤ,
    -(κ * Vterm g.L g.bd q ((R + 256 * u * x) / 2 ^ 28) ((S + 256 * v * y) / 2 ^ 28) (2 * Real.pi * ((k + γ) / n))) ≤
      unitK κ ku kd * ((1 - x) * (1 - y) * ang (tabW (mkFmtS n 64) o V00) k γ + (1 - x) * y * ang (tabW (mkFmtS n 64) o V01) k γ +
        x * (1 - y) * ang (tabW (mkFmtS n 64) o V10) k γ + x * y * ang (tabW (mkFmtS n 64) o V11) k γ)

theorem block_file {g : GridD} (hg : g.VolOK) {q : ℕ → Quad} {Kn : ℕ → Fin 2 → Fin 2 → ℤ} {kd : ℕ} (hq : RuleIs g q Kn kd) {κ : ℝ} (hκ : 0 < κ) {n m ku o o' : ℕ}
    (hn : fmtRC n = true) (hm : n = 2 ^ m) (ho : o + o' ≤ 2 ^ 61) {kx ky : List Key} {Cs : List PairE} {Cq : List (Coef × ℕ × ℕ)} (hCq : Cs.map Prod.snd = Cq)
    (hS : SetOK g Kn n ku o' kx ky Cs) {R u S v : ℕ} {X Y : List BC} (hX : ∀ c ∈ X, CellSP n g c.C kx c.S) (hY : ∀ c ∈ Y, CellSP n g c.C ky c.S)
    (sX : sideB R u X = true) (sY : sideB S v Y = true) (bX : ∀ c ∈ X, c.b ≤ 256) (bY : ∀ c ∈ Y, c.b ≤ 256) {V00 V01 V10 V11 : ℕ}
    (h : blockG (mkFmtS n 64) m Cq (o + o') X Y V00 V01 V10 V11 = true) : BlockB g q κ kd ku n o R u S v V00 V01 V10 V11 := by
  intro x hx y hy hr hs γ hγ k
  obtain ⟨c, hc, p, hp, e1, e2⟩ := sideB_ok sX hx
  obtain ⟨d, hd, p', hp', e1', e2'⟩ := sideB_ok sY hy
  have hab : ∀ {R u : ℕ} {L : List BC}, sideB R u L = true → ∀ c ∈ L, c.a < c.b := fun h c hc => by
    simp only [sideB, Bool.and_eq_true, List.all_eq_true] at h
    have := h.2 c hc
    simp only [BC.at, Bool.and_eq_true, Nat.blt_eq] at this
    exact this.2
  have cb := bX c hc; have db := bY d hd
  have ca := (hab sX c hc).le.trans cb; have da := (hab sY d hd).le.trans db
  simp only [blockG, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨h00, h01⟩, h10⟩, h11⟩, h⟩ := h
  have := pair_fileP hg hq hκ hn hm ho hCq hS (hX c hc) (hY d hd) (h c hc d hd) p hp (by rw [e1]; positivity) p' hp' (by rw [e1']; positivity) γ hγ k
  rw [e1, e1'] at this
  refine this.trans (le_of_eq ?_)
  congr 1
  have h64 := (fmtRC_ok hn).2
  simp only [ang, tabW_ip h64.1 h64.2 h00 h01 h10 h11 ca da, tabW_ip h64.1 h64.2 h00 h01 h10 h11 ca db, tabW_ip h64.1 h64.2 h00 h01 h10 h11 cb da, tabW_ip h64.1 h64.2 h00 h01 h10 h11 cb db]
  rw [e2, e2']
  ring
end SigmaFifteen.Num
