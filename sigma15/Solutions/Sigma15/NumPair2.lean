import Solutions.Sigma15.NumPair1
/-!
# The integer checker: derived strings of stored strings
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Num
open MeasureTheory Finset Tile

/-- the bounds of the lanes that the products need; `W` bounds `w` and `wt` -/
structure Der.BdW (F : Fmt) (W : ℕ) (d : Der) : Prop where
  m0 : LaneBd F d.m0 F.T
  m1 : LaneBd F d.m1 F.T
  up : LaneBd F d.up F.T
  gr : LaneBd F d.gr F.T
  gr0 : LaneBd F d.gr0 F.T
  dlrs : ∑ i ∈ range F.n, (ln F d.dl i + ln F d.rs i) ≤ 1536 * 12288
  dl : LaneBd F d.dl (2 ^ 25)
  rs : LaneBd F d.rs (2 ^ 25)
  dvrs : ∑ i ∈ range F.n, (ln F d.dv i + 64 * ln F d.rs i) ≤ 1536 * (64 * 12288 + 2 ^ 16)
  dv : LaneBd F d.dv (2 ^ 32)
  w : LaneBd F d.w W
  wt : LaneBd F d.wt W

/-- **The strings of the theory** from the four strings of a region. -/
theorem derive_soundS {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Fmt} (hF : F.OKw) {s : S4} {f : ℝ → ℝ → Ω → ℝ}
    (hf : ∀ p ∈ Set.Icc (0 : ℝ) 1, Ind (f p)) (hs : s.Spec F fun p i => dig μ F.n (f p) i)
    (h64 : F.w = 64) (h3 : s.small F = true) :
    ((derive F s).str F).Holds (Set.Icc 0 1) μ F.n f ∧ (derive F s).BdW F (128 * F.T) := by
  have hT := hF.T12
  have hT0 := hF.T_pos
  have hTr : (0 : ℝ) < F.T := by exact_mod_cast hT0
  obtain ⟨x0, h0⟩ := hs.m0.pkS hF
  obtain ⟨x1, h1⟩ := hs.m1.pkS hF
  obtain ⟨d, hd'⟩ := hs.dl.pkS hF
  obtain ⟨r, hr'⟩ := hs.rs.pkS hF
  have hds : ∑ i ∈ range F.n, (d i + r i) ≤ 1536 * 12288 := by
    have e := Nat.le_of_ble_eq_true h3
    rwa [add', (hd'.add hr').eq, lsum_val hF h64 (by norm_num) fun i _ => (hd'.add hr').le i] at e
  have hdr : ∀ i, d i + r i ≤ 1536 * 12288 := fun i => (per_le_sum (x := fun i => d i + r i) (by have := hF.n64; omega) (hd'.add hr').per i).trans hds
  have hd := hd'.imp (N := 2 ^ 25) fun i => by have := hdr i; omega
  have hr := hr'.imp (N := 2 ^ 25) fun i => by have := hdr i; omega
  have hTJ := Pk.constS hF F.T
  have hspr := (hd.add (hd.rotDS hF (by norm_num))).add hr
  have hhi := (hTJ.minS hF ((h0.maxS hF h1 (by omega) (by omega)).add hspr) (by omega) (by omega)).imp (N := F.T) fun i => min_le_left _ _
  have hlo := hTJ.sub ((h0.minS hF h1 (by omega) (by omega)).monusS hF hspr (by omega) (by omega)) fun i => by
    have := h0.le i; omega
  obtain ⟨hi, ehi⟩ : ∃ hi : ℤ → ℕ, hi = fun i => min F.T (max (x0 i) (x1 i) + (d i + d (i - 1) + r i)) := ⟨_, rfl⟩
  obtain ⟨lo, elo⟩ : ∃ lo : ℤ → ℕ, lo = fun i => F.T - (min (x0 i) (x1 i) - (d i + d (i - 1) + r i)) := ⟨_, rfl⟩
  rw [← ehi] at hhi
  rw [← elo] at hlo
  have hhiU := hhi.rotUS hF (by omega)
  have hloU := hlo.rotUS hF (by omega)
  have hdd := (((hhiU.add hlo).monusS hF hTJ (by omega) (by omega)).maxS hF ((hhi.add hloU).monusS hF hTJ (by omega) (by omega)) (by omega) (by omega)).imp
    (N := F.T) fun i => by have := hhi.le i; have := hhi.le (i + 1); have := hlo.le i; have := hlo.le (i + 1); omega
  have hgr := (hdd.maxS hF (hdd.rotDS hF (by omega)) (by omega) (by omega)).imp (N := F.T) fun i => max_le (hdd.le _) (hdd.le _)
  have h0U := h0.rotUS hF (by omega)
  have h1U := h1.rotUS hF (by omega)
  have hgr0 := (((h0U.monusS hF h0 (by omega) (by omega)).add (h0.monusS hF h0U (by omega) (by omega))).maxS hF
    ((h1U.monusS hF h1 (by omega) (by omega)).add (h1.monusS hF h1U (by omega) (by omega))) (by omega) (by omega)).imp
    (N := F.T) fun i => by have := h0.le i; have := h0.le (i + 1); have := h1.le i; have := h1.le (i + 1); omega
  have hdv := ((hd.smul 64).add ((hhi.vaS' hF).minS hF (hlo.vaS' hF) (by omega) (by omega))).imp (N := 2 ^ 32) fun i => by
    have := hd.le i; have := vaL_le F.T (hi i); omega
  have hw := ((hhi.cwS' hF).minS hF (hlo.cwS' hF) (by omega) (by omega)).imp (N := 128 * F.T) fun i => (min_le_left _ _).trans (cwL_le (hhi.le i))
  have hh2 := (hTJ.minS hF (hhi.add hhiU) (by omega) (by omega)).imp (N := F.T) fun i => min_le_left _ _
  have hl2 := (hTJ.minS hF (hlo.add hloU) (by omega) (by omega)).imp (N := F.T) fun i => min_le_left _ _
  have hwt := ((hh2.cwS' hF).minS hF (hl2.cwS' hF) (by omega) (by omega)).imp (N := 128 * F.T) fun i => (min_le_left _ _).trans (cwL_le (hh2.le i))
  refine ⟨?_, ⟨hs.m0, hs.m1, hhi.bd hhi.le, hgr.bd hgr.le, hgr0.bd hgr0.le, 
    by rw [sum_congr rfl fun i _ => by rw [show ln F (derive F s).dl i = d i from hd.ln_eq hF (by norm_num) i, show ln F (derive F s).rs i = r i from hr.ln_eq hF (by norm_num) i]]; exact hds,
    hd.bd hd.le, hr.bd hr.le, ?_, hdv.bd hdv.le, hw.bd hw.le, hwt.bd hwt.le⟩⟩
  rotate_left
  · have e : ∀ i ∈ range F.n, ln F (derive F s).dv i + 64 * ln F (derive F s).rs i ≤ 64 * (d i + r i) + 2 ^ 16 := fun i _ => by
      rw [show ln F (derive F s).dv i = _ from hdv.ln_eq hF (by norm_num) i, show ln F (derive F s).rs i = r i from hr.ln_eq hF (by norm_num) i]
      have := vaL_le F.T (hi i); omega
    refine (sum_le_sum e).trans ?_
    rw [sum_add_distrib, ← mul_sum, sum_const, card_range, smul_eq_mul]
    have := hF.n1536; omega
  have L0 : ∀ i, lan F (derive F s).m0 i = x0 i / F.T := h0.lanS hF (by omega)
  have L1 : ∀ i, lan F (derive F s).m1 i = x1 i / F.T := h1.lanS hF (by omega)
  have Ld : ∀ i, lan F (derive F s).dl i = d i / F.T := hd.lanS hF (by norm_num)
  have Lr : ∀ i, lan F (derive F s).rs i = r i / F.T := hr.lanS hF (by norm_num)
  have Lu : ∀ i, lan F (derive F s).up i = hi i / F.T := hhi.lanS hF (by omega)
  have Lg : ∀ i, lan F (derive F s).gr i = _ / F.T := hgr.lanS hF (by omega)
  have Lg0 : ∀ i, lan F (derive F s).gr0 i = _ / F.T := hgr0.lanS hF (by omega)
  have Lv : ∀ i, lan F (derive F s).dv i = _ / F.T := hdv.lanS hF (by norm_num)
  have Lw : ∀ i, lan F (derive F s).w i = _ / F.T := hw.lanS hF (by omega)
  have Lt : ∀ i, lan F (derive F s).wt i = _ / F.T := hwt.lanS hF (by omega)
  -- the enclosure of the digits
  have dm : ∀ p ∈ Set.Icc (0 : ℝ) 1, ∀ x : ℝ, 0 ≤ dig μ F.n (f p) x ∧ dig μ F.n (f p) x ≤ 1 := fun p hp x => dig_mem μ (hf p hp) x
  have en : ∀ p ∈ Set.Icc (0 : ℝ) 1, ∀ i : ℤ, F.T * dig μ F.n (f p) i ≤ hi i ∧ F.T * (1 - dig μ F.n (f p) i) ≤ lo i := by
    intro p hp i
    obtain ⟨E, ρ, -, hE⟩ := hs.dec p hp
    obtain ⟨e, e1, e2⟩ := hE i
    have e3 := (hE (i - 1)).2.1
    have l0 := L0 i; have l1 := L1 i
    have ld := Ld i; have ld' := Ld (i - 1); have lr := Lr i
    simp only [derive] at l0 l1 ld ld' lr
    dsimp only at e
    rw [l0, l1] at e; rw [ld] at e1; rw [ld'] at e3; rw [lr] at e2
    rw [ehi, elo]
    exact encl hT0 hp (dm p hp i).1 (dm p hp i).2 e e1 e3 e2
  have grd : ∀ p ∈ Set.Icc (0 : ℝ) 1, ∀ i : ℤ, F.T * |dig μ F.n (f p) (i + 1 : ℤ) - dig μ F.n (f p) i| ≤ (max (hi (i + 1) + lo i - F.T) (hi i + lo (i + 1) - F.T) : ℕ) :=
    fun p hp i => dle (en p hp i).1 (en p hp i).2 (en p hp (i + 1)).1 (en p hp (i + 1)).2
  constructor
  case ind => exact hf
  case per =>
    intro i
    simp only [Der.str, Num.lan, Int.add_emod_right, and_self]
  case dec => exact hs.dec
  case up_dig =>
    intro p hp i
    simp only [Der.str]
    rw [Lu, le_div_iff₀ hTr]; linarith [(en p hp i).1]
  case up_node =>
    intro i
    simp only [Der.str]
    rw [L0, L1, Lu, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    have a0 := h0.le i; have a1 := h1.le i
    have : x0 i ≤ hi i ∧ x1 i ≤ hi i := by rw [ehi]; dsimp only; omega
    constructor
    · gcongr; exact this.1
    · gcongr; exact this.2
  case gr_dig =>
    intro p hp i
    simp only [Der.str]
    have := grd p hp i
    rw [Lg, Lg, le_div_iff₀ hTr, le_div_iff₀ hTr, mul_comm _ (F.T : ℝ)]
    constructor
    · exact this.trans (by exact_mod_cast le_max_left _ _)
    · refine this.trans ?_
      rw [add_sub_cancel_right]; exact_mod_cast le_max_right _ _
  case gr0_node =>
    intro i
    simp only [Der.str]
    rw [L0, L0, L1, L1, Lg0, ← sub_div, ← sub_div, abs_div, abs_div, abs_of_pos hTr, absd, absd]
    constructor
    · gcongr; exact le_max_left _ _
    · gcongr; exact le_max_right _ _
  case va_dig =>
    intro p hp i
    simp only [Der.str]
    rw [Lv, Ld]
    have a1 := vaL_ge (en p hp i).1
    have a2 := vaL_ge (T := F.T) (h := lo i) (a := 1 - dig μ F.n (f p) i) (en p hp i).2
    rw [sub_sub_cancel, mul_comm (1 - _)] at a2
    have a3 := le_min a1 a2
    push_cast
    rw [div_div, div_sub_div _ _ (by positivity) (by positivity), le_div_iff₀ (by positivity)]
    have a4 := mul_le_mul_of_nonneg_right a3 hTr.le
    linarith
  case w_dig =>
    intro p hp i
    simp only [Der.str]
    refine ⟨?_, cw3_le_one (dm p hp i).1 (dm p hp i).2⟩
    have a1 := cwL_ge (hhi.le i) (dm p hp i).1 (dm p hp i).2 (en p hp i).1
    have a2 := cwL_ge (hlo.le i) (a := 1 - dig μ F.n (f p) i) (by linarith [(dm p hp i).2]) (by linarith [(dm p hp i).1]) (en p hp i).2
    rw [cw_symm] at a2
    have a3 := le_min a1 a2
    rw [Lw, div_div, le_div_iff₀ (by positivity)]; push_cast
    linarith
  case wt_dig =>
    intro p hp i g hg
    simp only [Der.str]
    have dg := dm p hp (i + g)
    refine ⟨?_, cw3_le_one dg.1 dg.2⟩
    obtain ⟨b1, b2⟩ := dig_between μ (n := F.n) (hf p hp) i hg
    have c1 := mul_le_mul_of_nonneg_left b1 hTr.le
    have c2 := mul_le_mul_of_nonneg_left b2 hTr.le
    have c3 := mul_le_mul_of_nonneg_left dg.1 hTr.le
    have c4 := mul_le_mul_of_nonneg_left dg.2 hTr.le
    have e1 := en p hp i; have e2 := en p hp (i + 1)
    have a1 := cwL_ge (hh2.le i) dg.1 dg.2 (by push_cast; exact le_min (by linarith) (by linarith [e1.1, e2.1]))
    have a2 := cwL_ge (hl2.le i) (a := 1 - dig μ F.n (f p) (i + g)) (by linarith [dg.2]) (by linarith [dg.1])
      (by push_cast; exact le_min (by linarith) (by linarith [e1.2, e2.2]))
    rw [cw_symm] at a2
    have a3 := le_min a1 a2
    rw [Lt, div_div, le_div_iff₀ (by positivity)]; push_cast
    linarith


/-- the derived strings in the theory's units: the covariance factors in units of `1 / 16` -/
def Der.strS (F : Fmt) (d : Der) : Str := { d.str F with w := fun i => lan F d.w i / 16, wt := fun i => lan F d.wt i / 16 }
theorem deriveS_soundW {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Fmt} (hF : F.OKw) {s : S4} {f : ℝ → ℝ → Ω → ℝ}
    (hf : ∀ p ∈ Set.Icc (0 : ℝ) 1, Ind (f p)) (h64 : F.w = 64) (h3 : s.small F = true) (hs : s.Spec F fun p i => dig μ F.n (f p) i) :
    ((deriveS F s).strS F).Holds (Set.Icc 0 1) μ F.n f ∧ (deriveS F s).BdW F (2 ^ 15 + 1) := by
  obtain ⟨H, B⟩ := derive_soundS hF hf hs h64 h3
  have hT := hF.T12
  have hTr : (0 : ℝ) < F.T := by exact_mod_cast hF.T_pos
  obtain ⟨w, hw⟩ := B.w.pkS hF
  obtain ⟨wt, hwt⟩ := B.wt.pkS hF
  have sw := hw.shr4 hF (by omega)
  have swt := hwt.shr4 hF (by omega)
  have q : ∀ a : ℕ, (a : ℝ) / F.T / 256 ≤ ((a / 16 + 1 : ℕ) : ℝ) / F.T / 16 := fun a => by
    have : (a : ℝ) ≤ ((a / 16 + 1 : ℕ) : ℝ) * 16 := by exact_mod_cast (show a ≤ (a / 16 + 1) * 16 by omega)
    rw [div_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_right this (show (0 : ℝ) ≤ F.T * 16 by positivity)
    linarith
  have ew : ∀ i, ((derive F s).str F).w i ≤ ((deriveS F s).strS F).w i := fun i => by
    have e1 := hw.lanS hF (by omega) i
    have e2 : lan F (deriveS F s).w i = _ := sw.lanS hF (by omega) i
    simp only [Der.strS, Der.str]; rw [e1, e2]; exact q _
  have ewt : ∀ i, ((derive F s).str F).wt i ≤ ((deriveS F s).strS F).wt i := fun i => by
    have e1 := hwt.lanS hF (by omega) i
    have e2 : lan F (deriveS F s).wt i = _ := swt.lanS hF (by omega) i
    simp only [Der.strS, Der.str]; rw [e1, e2]; exact q _
  refine ⟨⟨H.ind, fun i => ?_, H.dec, H.up_dig, H.up_node, H.gr_dig, H.gr0_node, H.va_dig, fun p hp i => ⟨(H.w_dig p hp i).1.trans (ew i), (H.w_dig p hp i).2⟩,
      fun p hp i g hg => ⟨(H.wt_dig p hp i g hg).1.trans (ewt i), (H.wt_dig p hp i g hg).2⟩⟩,
    ⟨B.m0, B.m1, B.up, B.gr, B.gr0, B.dlrs, B.dl, B.rs, B.dvrs, B.dv, sw.bd fun i => (sw.le i).trans (by omega), swt.bd fun i => (swt.le i).trans (by omega)⟩⟩
  simp only [Der.strS, Der.str, Num.lan, Int.add_emod_right, and_self]
end SigmaFifteen.Num
