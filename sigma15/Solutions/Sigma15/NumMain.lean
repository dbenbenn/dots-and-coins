import Solutions.Sigma15.NumReg
import Solutions.Sigma15.NumDer
/-!
# The integer checker: the pair term on a pair of cells of distances
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Num
open MeasureTheory SigmaFourteen Finset Tile

theorem _root_.SigmaFifteen.Tile.Str.Holds.mono {Ω : Type*} [MeasurableSpace Ω] {J J' : Set ℝ} {μ : Measure Ω} {n : ℕ} {f : ℝ → ℝ → Ω → ℝ} {X : Str} (h : X.Holds J μ n f)
    (hJ : J' ⊆ J) : X.Holds J' μ n f :=
  ⟨fun p hp => h.ind p (hJ hp), h.per, fun p hp => h.dec p (hJ hp), fun p hp => h.up_dig p (hJ hp), h.up_node, fun p hp => h.gr_dig p (hJ hp), h.gr0_node,
    fun p hp => h.va_dig p (hJ hp), fun p hp => h.w_dig p (hJ hp), fun p hp => h.wt_dig p (hJ hp)⟩

/-- Strings that hold for every family: digits `1/2 ± 1/2`. -/
def triv : Str where
  m0 := fun _ => 1 / 2
  m1 := fun _ => 1 / 2
  dl := fun _ => 0
  rs := fun _ => 1 / 2
  up := fun _ => 1
  gr := fun _ => 1
  gr0 := fun _ => 0
  va := fun _ => 1 / 4
  w := fun _ => 1 / 2
  w3 := fun _ => 1
  wt := fun _ => 1 / 2
  w3t := fun _ => 1

theorem cw_half (a : ℝ) : cw a ≤ 1 / 2 := by
  unfold cw
  rw [show (1 / 2 : ℝ) = √(1 / 4) by rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (a - 1 / 2)])
theorem cw3_one {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) : cw3 a ≤ 1 :=
  mul_le_one₀ (Real.rpow_le_one h0 h1 (by norm_num)) (Real.rpow_nonneg (by linarith) _) (Real.rpow_le_one (by linarith) (by linarith) (by norm_num))

theorem triv_holds {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} {J : Set ℝ} {f : ℝ → ℝ → Ω → ℝ} (hf : ∀ p ∈ J, Ind (f p)) :
    triv.Holds J μ n f := by
  have h := fun p (hp : p ∈ J) (x : ℝ) => dig_mem μ (n := n) (hf p hp) x
  refine ⟨hf, fun i => by simp [triv], fun p hp => ⟨fun _ => 0, fun i => dig μ n (f p) i - 1 / 2, fun _ => rfl, fun i => ⟨by simp only [triv]; ring, by simp [triv], ?_⟩⟩,
    fun p hp i => (h p hp i).2, fun i => by norm_num [triv], fun p hp i => ?_, fun i => by simp [triv], fun p hp i => ?_,
    fun p hp i => ⟨cw_half _, cw3_one (h p hp i).1 (h p hp i).2⟩, fun p hp i g _ => ⟨cw_half _, cw3_one (h p hp _).1 (h p hp _).2⟩⟩
  · have := h p hp i; simp only [triv]; rw [abs_le]; constructor <;> linarith
  · have h1 := h p hp i; have h2 := h p hp (i + 1 : ℤ); simp only [triv]
    constructor <;> (rw [abs_le]; constructor <;> linarith)
  · simp only [triv]; nlinarith [sq_nonneg (dig μ n (f p) i - 1 / 2)]

theorem dcor_const {n : ℕ} (hn : 0 < n) (a b : ℝ) (k : ℤ) : dcor n (fun _ => a) (fun _ => b) k = a * b := by
  have : (n : ℝ) ≠ 0 := by positivity
  simp only [dcor, sum_const, card_range, nsmul_eq_mul]; field_simp

theorem two_triv {n : ℕ} (hn : 0 < n) {K p p' g : ℝ} (hK : K ≤ 0) (k : ℤ) : two n triv triv K p p' k g = |K| * (7 / 2) := by
  simp only [two, ang, Tile.main, lin, triv, dcor_const hn, abs_of_nonpos hK]; ring

/-! ### One region -/
/-- The data of one region for a pair of cells: the box, its directions and levels, the hints for both cells, the bound. -/
structure BinD where
  b : Box
  (uc uh la lb ld : ℕ)
  (H H' : RegH)
  BB : ℕ
def BinD.G (d : BinD) : Reg := regN d.uc d.uh d.la d.lb d.ld
/-- the value of the bound -/
def BinD.val (d : BinD) (F : Fmt) : ℝ := d.BB / (2 ^ 16 * F.n * (F.T : ℝ) ^ 2)
/-- the checks of one region (kernel) -/
def binChk (tab : ℕ) (C C' : Cell) (F : Fmt) (AN AN' : ℕ) (d : BinD) : Bool :=
  regChk tab d.uc d.uh d.la d.lb d.ld && boxChk tab d.b d.uc d.uh d.la d.lb d.ld && regionOK tab d.b C F AN d.H && regionOK tab d.b C' F AN' d.H' &&
    (fun s s' => s4OK F s && s4OK F s' && (fun X Y => pairLe F X (X.rev F) Y (Y.rev F) d.BB) (derive F s) (derive F s')) (region tab d.b C F d.H) (region tab d.b C' F d.H') &&
    Nat.ble d.H.cnt 512 && Nat.ble d.H'.cnt 512 && Nat.blt d.BB (2 ^ 126)

variable {tab : ℕ} {C C' : Cell} {F : Fmt} {AN AN' : ℕ}
theorem strings_sound {b : Box} {G : Reg} {H : RegH} (ht : TabOK tab) (hb : b.OK G) (hG : G.OK) (hC : C.OK) (hF : F.OK) (hA : annOK C AN 16384 0 = true) (hcnt : H.cnt ≤ 512)
    (h : regionOK tab b C F AN H = true) (h4 : s4OK F (region tab b C F H) = true) :
    ((derive F (region tab b C F H)).str F).Holds (Set.Icc 0 1) (nu G.R) F.n (fun p => fam G.R 1 (C.rr p)) ∧ (derive F (region tab b C F H)).Bd F := by
  obtain ⟨hR, -⟩ := reg_law hG
  have := hR.isProbabilityMeasure
  refine derive_sound hF (fun p _ => ind_fam hR.meas hR.lo 1 _) ?_
  have h1 := region_sound ht hb hG hC hF hA hcnt h h4
  have e : (fun (p : ℝ) (i : ℤ) => dig (nu G.R) F.n (fam G.R 1 (C.rr p)) i) = fun (p : ℝ) (i : ℤ) => dig (nu G.R) F.n (fun t y => fN (circ (C.rr p) (2 * Real.pi * t)) y) i := by
    ext p i; exact (dig_fam hR.meas hR.pos (PartA2.ne_top_of_subset hR.hex) F.n (C.rr p) i).1
  rw [e]; exact h1

/-! ### All regions -/
section
variable {ι : Type*} {L : ℕ} {bd : ℕ → ℝ} {I : Finset ι} {R : ι → Set PQ} {lb : ι → ℕ}
/-- the strings of a bin: from the checker if there are data, trivial otherwise, and always for `D` -/
def strOf (F : Fmt) (tab : ℕ) (C : Cell) (H : BinD → RegH) (o : Option BinD) (a : Fin 2) : Str :=
  match a, o with
  | 1, some d => (derive F (region tab d.b C F (H d))).str F
  | _, _ => triv
/-- the bound of a bin per unit of area and coefficient -/
def cst (F : Fmt) (o : Option BinD) : ℝ := match o with
  | some d => d.val F
  | none => 7 / 2

/-- **The pair term for a pair of cells of distances**: `N N'` in the bins with data, the trivial bound of `N N'` elsewhere, nonnegative coefficients dropped. -/
theorem pair_bound (ht : TabOK tab) (hC : C.OK) (hC' : C'.OK) (hF : F.OK) (hA : annOK C AN 16384 0 = true) (hA' : annOK C' AN' 16384 0 = true) (HB : Bins L bd I R lb)
    (hbd : ∀ l, 0 < bd l) {q : ℕ → Quad} (hq : ∀ i ∈ I, ∀ a a', (a, a') ≠ (1, 1) → 0 ≤ (q (lb i)).K a a') {cert : ι → Option BinD}
    (hc : ∀ i ∈ I, ∀ d, cert i = some d → R i = d.G.R ∧ binChk tab C C' F AN AN' d = true)
    {κ r s θ : ℝ} (hκ : 0 ≤ κ) (hr : r ∈ Set.Icc C.r0 C.r1) (hs : s ∈ Set.Icc C'.r0 C'.r1) (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi) :
    -(κ * Vterm L bd q r s θ) ≤ κ * ∑ i ∈ I, 6 * volume.real (R i) * (max 0 (-(q (lb i)).K 1 1) * cst F (cert i)) := by
  have hn : 0 < F.n := by have := hF.n64; omega
  have key : ∀ (C : Cell), C.OK → 0 < C.r0 ∧ C.r0 < C.r1 := by
    rintro C ⟨rc, rho, a1, a2, a3, a4, rfl⟩
    have e1 : ((mkCell rc rho).rl : ℝ) = rc - rho := by simp only [mkCell, sub']; push_cast [Nat.cast_sub (show rho ≤ rc by omega)]; ring
    have e2 : ((mkCell rc rho).rp : ℝ) = rc + rho := by simp [mkCell]
    have b1 : (1 : ℝ) ≤ rho := by exact_mod_cast a1
    have b2 : (rho : ℝ) + 1 ≤ rc := by exact_mod_cast a3
    unfold Cell.r0 Cell.r1; rw [e1, e2]
    constructor
    · apply div_pos <;> [linarith; norm_num]
    · gcongr; linarith
  have prm : ∀ {C : Cell}, C.OK → ∀ {r : ℝ}, r ∈ Set.Icc C.r0 C.r1 → ∃ p ∈ Set.Icc (0 : ℝ) 1, r = (1 - p) * C.r0 + p * C.r1 := by
    intro C hC r hr
    have h := (key C hC).2
    refine ⟨(r - C.r0) / (C.r1 - C.r0), ⟨div_nonneg (by linarith [hr.1]) (by linarith), (div_le_one (by linarith)).2 (by linarith [hr.2])⟩, ?_⟩
    have : C.r1 - C.r0 ≠ 0 := by linarith
    field_simp; ring
  obtain ⟨p, hp, rfl⟩ := prm hC hr
  obtain ⟨p', hp', rfl⟩ := prm hC' hs
  obtain ⟨k, g, hg, -, rfl⟩ := angle_cell hn h0 h1
  have r0 : 0 < (1 - p) * C.r0 + p * C.r1 := (key C hC).1.trans_le hr.1
  have s0 : 0 < (1 - p') * C'.r0 + p' * C'.r1 := (key C' hC').1.trans_le hs.1
  -- the strings
  have parts : ∀ i ∈ I, ∀ d, cert i = some d → regChk tab d.uc d.uh d.la d.lb d.ld = true ∧ boxChk tab d.b d.uc d.uh d.la d.lb d.ld = true ∧ regionOK tab d.b C F AN d.H = true ∧
      regionOK tab d.b C' F AN' d.H' = true ∧ s4OK F (region tab d.b C F d.H) = true ∧ s4OK F (region tab d.b C' F d.H') = true ∧
      pairLe F (derive F (region tab d.b C F d.H)) ((derive F (region tab d.b C F d.H)).rev F) (derive F (region tab d.b C' F d.H')) ((derive F (region tab d.b C' F d.H')).rev F) d.BB = true ∧
      d.H.cnt ≤ 512 ∧ d.H'.cnt ≤ 512 ∧ d.BB < 2 ^ 126 := by
    intro i hi d hd
    have h := (hc i hi d hd).2
    rw [binChk] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨p1, p2⟩, p3⟩, p4⟩, ⟨p5, p6⟩, p7⟩, p8⟩, p9⟩, p10⟩ := h
    exact ⟨p1, p2, p3, p4, p5, p6, p7, Nat.le_of_ble_eq_true p8, Nat.le_of_ble_eq_true p9, by simpa [Nat.blt_eq] using p10⟩
  have str : ∀ (C : Cell) (AN : ℕ) (H : BinD → RegH), C.OK → annOK C AN 16384 0 = true →
      (∀ i ∈ I, ∀ d, cert i = some d → regionOK tab d.b C F AN (H d) = true ∧ s4OK F (region tab d.b C F (H d)) = true ∧ (H d).cnt ≤ 512) →
      CellStr F.n I R C.r0 C.r1 (fun i a => strOf F tab C H (cert i) a) := by
    intro C AN H hC hA hH i hi hv a
    have hfin := HB.fin hi
    have : IsProbabilityMeasure (nu (R i)) := ProbabilityTheory.cond_isProbabilityMeasure_of_finite hv hfin
    have tr : triv.Holds (pos C.r0 C.r1) (nu (R i)) F.n fun p => fam (R i) a ((1 - p) * C.r0 + p * C.r1) :=
      triv_holds fun p _ => ind_fam (HB.meas i hi) (HB.lo i hi) a _
    change (strOf F tab C H (cert i) a).Holds _ _ _ _
    cases hcert : cert i with
    | none =>
      rw [show strOf F tab C H none a = triv by unfold strOf; split <;> simp_all]; exact tr
    | some d =>
      obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
      · exact tr
      · obtain ⟨p1, p2, -⟩ := parts i hi d hcert
        obtain ⟨q1, q2, q3⟩ := hH i hi d hcert
        have hG := regN_ok ht p1
        have := (strings_sound ht (box_ok ht p1 p2) hG hC hF hA q3 q1 q2).1.mono (J' := pos C.r0 C.r1) fun p hp => hp.1
        have e := (hc i hi d hcert).1
        rw [e]; exact this
  have sX := str C AN BinD.H hC hA fun i hi d hd => by obtain ⟨-, -, h1, -, h2, -, -, h3, -⟩ := parts i hi d hd; exact ⟨h1, h2, h3⟩
  have sY := str C' AN' BinD.H' hC' hA' fun i hi d hd => by obtain ⟨-, -, -, h1, -, h2, -, -, h3, -⟩ := parts i hi d hd; exact ⟨h1, h2, h3⟩
  -- the bounds
  have main := pair_cell HB hbd q hκ hn sX sY hp hp' hg k r0 s0
    (fun i a a' => if (a, a') = (1, 1) then max 0 (-(q (lb i)).K 1 1) * cst F (cert i) else 0) ?_
  · refine main.trans (le_of_eq ?_)
    congr 1; refine sum_congr rfl fun i _ => ?_
    simp [Fin.sum_univ_two]
  · intro i hi a a'
    by_cases ha : (a, a') = (1, 1)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj ha
      simp only [if_true]
      rcases le_total 0 ((q (lb i)).K 1 1) with hK | hK
      · right; right; refine ⟨hK, ?_⟩; rw [max_eq_left (by linarith), zero_mul]
      · left
        rw [max_eq_right (by linarith), ← abs_of_nonpos hK]
        cases hcert : cert i with
        | none => exact (two_triv hn hK k).le
        | some d =>
          obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := parts i hi d hcert
          have hG := regN_ok ht p1
          have hb := box_ok ht p1 p2
          exact pairLe_sound hF (strings_sound ht hb hG hC hF hA p8 p3 p5).2 (strings_sound ht hb hG hC' hF hA' p9 p4 p6).2 p10 p7 hK hp hp' hg k
    · simp only [ha, if_false]
      exact Or.inr (Or.inr ⟨hq i hi a a' ha, le_rfl⟩)
end

/-! ### The grid of bins -/
/-- **The bins of a grid**: `A` equal directions between `0` and `π / 6`, one level per band. -/
theorem grid_bins {L A : ℕ} (hA : 0 < A) {bd : ℕ → ℝ} (h1 : 1 ≤ bd 0) (hm : Monotone bd) :
    Bins L bd (range L ×ˢ range A) (fun i => Bin (Real.pi / 6 * i.2 / A) (Real.pi / 6 * (i.2 + 1 : ℕ) / A) (bd i.1) (bd (i.1 + 1))) Prod.fst := by
  have hb : ∀ l, 0 < bd l := fun l => by linarith [hm (Nat.zero_le l)]
  have hAr : (0 : ℝ) < A := by exact_mod_cast hA
  have hpi := Real.pi_pos
  have hu : Monotone fun j : ℕ => Real.pi / 6 * j / A := fun i j h => by
    have : (i : ℝ) ≤ j := by exact_mod_cast h
    dsimp only; gcongr
  refine ⟨fun i hi => measurableSet_Bin _ _ _ _ (by positivity) ?_, fun i _ y h => h.1, fun i _ y h => (h1.trans (hm (Nat.zero_le _))).trans h.2.1, fun i hi => ?_, fun l hl => ?_⟩
  · have h2 := mem_range.1 (mem_product.1 hi).2
    have : ((i.2 + 1 : ℕ) : ℝ) ≤ A := by exact_mod_cast h2
    rw [div_le_iff₀ hAr]; gcongr
  · exact mem_range.1 (mem_product.1 hi).1
  · filter_upwards [bins_cover bd l (hb l) (hm (Nat.le_succ l)) (A := A) (B := 1) (fun j => Real.pi / 6 * j / A) (fun j => if j = 0 then bd l else bd (l + 1)) hu
      (monotone_nat_of_le_succ fun j => by rcases j with _ | j <;> simp [hm (Nat.le_succ l)]) (by simp) (by field_simp) (by simp) (by simp)] with y hy
    rw [hy]
    have : (range L ×ˢ range A).filter (fun i => i.1 = l) = (range A).image fun j => (l, j) := by
      ext ⟨x, j⟩; simp only [mem_filter, mem_product, mem_range, mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨-, h⟩, rfl⟩; exact ⟨j, h, rfl, rfl⟩
      · rintro ⟨j', h, rfl, rfl⟩; exact ⟨⟨hl, h⟩, rfl⟩
    rw [this, sum_image fun a _ b _ h => (Prod.mk.inj h).2]
    simp
end SigmaFifteen.Num
