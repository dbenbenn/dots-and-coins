import Solutions.Sigma14.PartG7
/-!
# Lower bounds of the excess on small boxes near the lattice point `0`

For `|x| ≤ 1/2` only four copies can cut a point of the sector, so the list is fixed. On every cell of directions the part of the hexagon outside the
circle of squared radius `53/50` that the copies leave is at least a triangle minus a triangle.
-/
set_option autoImplicit false
namespace SigmaFourteen.PartI
open MeasureTheory Set PartC1 PartC2 Check PartD PartG

noncomputable section
set_option maxRecDepth 20000

def E4 : List Cp := [⟨Nat.mul (nat_lit 16) U, Nat.mul (nat_lit 16) U⟩, ⟨Nat.mul (nat_lit 18) U, Nat.mul (nat_lit 16) U⟩, ⟨Nat.mul (nat_lit 17) U, Nat.mul (nat_lit 17) U⟩, ⟨Nat.mul (nat_lit 17) U, Nat.mul (nat_lit 15) U⟩]

def eC2 (w z1 z2 k1 k2 : ℕ) : ℕ := cnd (and2 (Nat.ble z1 k1) (Nat.ble z2 k2)) (Nat.mul w (Nat.sub (Nat.mul k1 k2) (Nat.mul z1 z2))) (nat_lit 0)
def eC (b : Bp) (vc : Vc) : ℕ := @Vc.rec (fun _ => ℕ) (fun V1 V2 _ _ _ _ z1 z2 => eC2 (Nat.sub V2 V1) z1 z2 (sfs b V1 E4 U) (sfs b V2 E4 U)) vc
/-- a chain of cells of directions, from `V` up -/
def eS (b : Bp) (l : List ℕ) : ℕ → ℕ := @List.rec ℕ (fun _ => ℕ → ℕ) (fun _ => nat_lit 0) (fun W _ ih V => Nat.add (eC b (cellVc V W)) (ih W)) l
def eT (l : List ℕ) (n : ℕ) : Bp → ℕ := @Nat.rec (fun _ => Bp → ℕ) (fun _ => nat_lit 0) (fun _ ih b => Nat.add (Nat.add (eS b l (nat_lit 0)) (eS (refB b) l (nat_lit 0))) (ih (rotB b))) n
/-- the chain is increasing and stays below `512` -/
def chain : List ℕ → ℕ → Prop
  | [], _ => True
  | W :: l, V => V < W ∧ W ≤ 512 ∧ chain l W
def eOk (l : List ℕ) (p q Hp Hq t : ℕ) : Bool := Nat.ble (Nat.shiftLeft t (nat_lit 64)) (eT l (nat_lit 6) (mkB p q Hp Hq))

variable {x0 w1 w2 : PQ} {b : Bp}

lemma near_hex {y z : PQ} (hy : y ∈ Hex) (hs : y ∈ Cone 0 (1 / 3)) (hz : nsq z ≤ 2 * ip y z) : -(16 / 100) ≤ z.1 ∧ z.1 ≤ 216 / 100 ∧ -(67 / 100) ≤ z.2 ∧ z.2 ≤ 101 / 100 := by
  have hp := fst_le_of_Hex hy
  obtain ⟨h1, h2, h3⟩ := hs
  obtain ⟨p, q⟩ := y
  obtain ⟨u, w⟩ := z
  simp only [nsq, ip] at *
  have q0 : 0 ≤ q := by linarith
  have key : (u - p) ^ 2 + 3 * (w - q) ^ 2 ≤ p ^ 2 + 3 * q ^ 2 := by nlinarith
  have qq : 3 * q ^ 2 ≤ p ^ 2 / 3 := by nlinarith
  have pp : p ^ 2 ≤ 1 := by nlinarith
  have a1 : (u - p) ^ 2 ≤ (116 / 100 * p) ^ 2 := by nlinarith [sq_nonneg (w - q)]
  have a2 : (w - q) ^ 2 ≤ (67 / 100) ^ 2 := by nlinarith [sq_nonneg (u - p)]
  have b1 := abs_le.1 (abs_le_of_sq_le_sq a1 (by linarith))
  have b2 := abs_le.1 (abs_le_of_sq_le_sq a2 (by norm_num))
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma ED_sub {x : PQ} (h1 : |x.1| ≤ 1 / 2) (h2 : |x.2| ≤ 1 / 2) : ED (Cs x E4) ∩ Cone 0 (1 / 3) ⊆ ESet x := by
  rintro y ⟨⟨hy, hc, hD⟩, hs⟩
  refine ⟨hy, hc, fun i j => ?_⟩
  by_contra hn
  obtain ⟨z1, z2, z3, z4⟩ := near_hex hy hs (not_lt.1 hn)
  simp only [latPt, Prod.fst_add, Prod.snd_add] at z1 z2 z3 z4
  rw [abs_le] at h1 h2
  have m1 : -1 < 2 * i + j := by
    have : (-1 : ℝ) < 2 * (i : ℝ) + j := by linarith [h1.2]
    exact_mod_cast this
  have m2 : 2 * i + j < 3 := by
    have : 2 * (i : ℝ) + j < 3 := by linarith [h1.1]
    exact_mod_cast this
  have m3 : -2 < j := by
    have : (-2 : ℝ) < j := by linarith [h2.2]
    exact_mod_cast this
  have m4 : j < 2 := by
    have : (j : ℝ) < 2 := by linarith [h2.1]
    exact_mod_cast this
  have mem : ∀ a c : ℕ, (⟨a * U, c * U⟩ : Cp) ∈ E4 → latPt i j = ((a : ℝ) - 16, (c : ℝ) - 16) → False := fun a c hm e => by
    refine hn (hD _ ⟨_, hm, ?_⟩)
    rw [cpv_mul, e]
  have hj : j = -1 ∨ j = 0 ∨ j = 1 := by omega
  rcases hj with rfl | rfl | rfl
  · have : i = 1 := by omega
    subst this
    exact mem 17 15 (by unfold E4; exact .tail _ (.tail _ (.tail _ (.head _)))) (by unfold latPt; ext <;> norm_num)
  · have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · exact mem 16 16 (by unfold E4; exact .head _) (by unfold latPt; ext <;> norm_num)
    · exact mem 18 16 (by unfold E4; exact .tail _ (.head _)) (by unfold latPt; ext <;> norm_num)
  · have : i = 0 := by omega
    subst this
    exact mem 17 17 (by unfold E4; exact .tail _ (.tail _ (.head _))) (by unfold latPt; ext <;> norm_num)

/-- all positions of the box are near `0` -/
def Near (x0 w1 w2 : PQ) : Prop := ∀ s t : ℝ, |s| + |t| ≤ 1 → |(pt x0 w1 w2 s t).1| ≤ 1 / 2 ∧ |(pt x0 w1 w2 s t).2| ≤ 1 / 2

lemma eC2_eq (w z1 z2 k1 k2 : ℕ) : eC2 w z1 z2 k1 k2 = if and2 (Nat.ble z1 k1) (Nat.ble z2 k2) = true then w * (k1 * k2 - z1 * z2) else 0 := cnd_eq _ _ _

lemma eC_le {V1 V2 : ℕ} (h : V1 < V2) (h2 : V2 ≤ 512) (hB : BOK b x0 w1 w2) (hn : Near x0 w1 w2) {s t : ℝ} (hst : |s| + |t| ≤ 1) :
    (eC b (cellVc V1 V2) : ℝ) ≤ volume.real (ESet (pt x0 w1 w2 s t) ∩ Cone (vr V1) (vr V2)) * (3072 * 2 ^ 80) := by
  obtain ⟨z1, z2, e, hv⟩ := cellVc_ok h h2
  have ee : eC b (cellVc V1 V2) = eC2 (V2 - V1) z1 z2 (sfs b V1 E4 U) (sfs b V2 E4 U) := by rw [e]; rfl
  rw [ee, eC2_eq]
  split_ifs with hz
  swap; · rw [Nat.cast_zero]; positivity
  obtain ⟨l1, l2⟩ := and2_iff.1 hz
  rw [Nat.ble_eq] at l1 l2
  obtain ⟨m1, s1⟩ := sfs_safe (V := V1) hB hst E4 U
  obtain ⟨m2, s2⟩ := sfs_safe (V := V2) hB hst E4 U
  generalize sfs b V1 E4 U = k1 at *
  generalize sfs b V2 E4 U = k2 at *
  have f : ∀ k : ℕ, k ≤ U → (k : ℝ) / 2 ^ 40 ≤ 1 := fun k hk => by
    rw [div_le_one (by positivity), ← eU]; exact Nat.cast_le.2 hk
  have g : ∀ z k : ℕ, z ≤ k → (z : ℝ) / 2 ^ 40 ≤ (k : ℝ) / 2 ^ 40 := fun z k hk => by
    have : (z : ℝ) ≤ k := Nat.cast_le.2 hk
    gcongr
  have key := cellE (vr_nonneg V1) (vr_lt h) (vr_le h2) hv.hz s1 s2 (f _ m1) (f _ m2) (g _ _ l1) (g _ _ l2)
  have sub : ED (Cs (pt x0 w1 w2 s t) E4) ∩ Cone (vr V1) (vr V2) ⊆ ESet (pt x0 w1 w2 s t) ∩ Cone (vr V1) (vr V2) := fun y hy =>
    ⟨ED_sub (hn s t hst).1 (hn s t hst).2 ⟨hy.1, hy.2.1, by have := mul_nonneg (vr_nonneg V1) hy.2.1.le; linarith [hy.2.2.1],
      hy.2.2.2.trans (mul_le_mul_of_nonneg_right (vr_le h2) hy.2.1.le)⟩, hy.2⟩
  have mono := measureReal_mono (μ := volume) sub (PartA2.ne_top_of_subset fun y h => h.1.1)
  have fin := mul_le_mul_of_nonneg_right (key.trans mono) (by positivity : (0 : ℝ) ≤ 3072 * 2 ^ 80)
  refine le_trans (le_of_eq ?_) fin
  rw [Nat.cast_mul, Nat.cast_sub h.le, Nat.cast_sub (Nat.mul_le_mul l1 l2)]
  unfold vr; push_cast; ring

lemma eS_le (hB : BOK b x0 w1 w2) (hn : Near x0 w1 w2) {s t : ℝ} (hst : |s| + |t| ≤ 1) : ∀ (l : List ℕ) (V : ℕ), V ≤ 512 → chain l V →
    (eS b l V : ℝ) ≤ volume.real (ESet (pt x0 w1 w2 s t) ∩ Cone (vr V) (1 / 3)) * (3072 * 2 ^ 80)
  | [], V, _, _ => by
    have : eS b [] V = 0 := rfl
    rw [this, Nat.cast_zero]; positivity
  | W :: l, V, hV, hc => by
    obtain ⟨h1, h2, h3⟩ := hc
    have e : eS b (W :: l) V = eC b (cellVc V W) + eS b l W := rfl
    have a := eC_le h1 h2 hB hn hst
    have c := eS_le hB hn hst l W h2 h3
    have d := le_split (ESet (pt x0 w1 w2 s t)) (PartA2.ne_top_of_subset fun y h => h.1) (vr_lt h1).le (vr_le h2)
    rw [e, Nat.cast_add]
    have := mul_le_mul_of_nonneg_right d (by positivity : (0 : ℝ) ≤ 3072 * 2 ^ 80)
    linarith

/-- the excess of the sector -/
def E0 (x : PQ) : ℝ := volume.real (ESet x ∩ Sec) * (3072 * 2 ^ 80)

lemma eT_succ (l : List ℕ) (n : ℕ) (b : Bp) : eT l (n + 1) b = eS b l 0 + eS (refB b) l 0 + eT l n (rotB b) := rfl

/-- all images are near `0` -/
def Near' (x0 w1 w2 : PQ) : Prop := ∀ s t : ℝ, |s| + |t| ≤ 1 → nsq (pt x0 w1 w2 s t) ≤ 1 / 4

lemma Near'.near (h : Near' x0 w1 w2) : Near x0 w1 w2 := fun s t hst => by
  have := h s t hst
  simp only [nsq] at this
  exact ⟨abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (pt x0 w1 w2 s t).2]) (by norm_num), abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (pt x0 w1 w2 s t).1]) (by norm_num)⟩
lemma Near'.rot (h : Near' x0 w1 w2) : Near' (rotL x0) (rotL w1) (rotL w2) := fun s t hst => by rw [← rotL_pt, nsq_rotL]; exact h s t hst
lemma Near'.ref (h : Near' x0 w1 w2) : Near' (refL x0) (refL w1) (refL w2) := fun s t hst => by rw [← refL_pt, nsq_refL]; exact h s t hst

lemma eT_le {l : List ℕ} (hl : chain l 0) : ∀ (n : ℕ) {b : Bp} {x0 w1 w2 : PQ} (_ : GB b x0 w1 w2) (_ : Near' x0 w1 w2) {s t : ℝ} (_ : |s| + |t| ≤ 1),
    (eT l n b : ℝ) ≤ ∑ i ∈ Finset.range n, (E0 (rotL^[i] (pt x0 w1 w2 s t)) + E0 (refL (rotL^[i] (pt x0 w1 w2 s t))))
  | 0, b, _, _, _, _, _, _, _, _ => by
    have : eT l 0 b = 0 := rfl
    rw [this]; simp
  | n + 1, b, x0, w1, w2, hb, hn, s, t, hst => by
    have v0 : vr 0 = 0 := by unfold vr; norm_num
    have a := eS_le hb.bok hn.near hst l 0 (by norm_num) hl
    have c := eS_le hb.ref.bok hn.ref.near hst l 0 (by norm_num) hl
    have d := eT_le hl n hb.rot hn.rot hst
    rw [v0] at a c
    rw [eT_succ, Nat.cast_add, Nat.cast_add]
    simp only [Finset.sum_range_succ', ← refL_pt, ← rotL_pt, ← Function.iterate_succ_apply, Function.iterate_zero, id_eq] at c d ⊢
    have a' : (eS b l 0 : ℝ) ≤ E0 (pt x0 w1 w2 s t) := a
    have c' : (eS (refB b) l 0 : ℝ) ≤ E0 (refL (pt x0 w1 w2 s t)) := c
    linarith

lemma eOk_eq (l : List ℕ) (p q Hp Hq t : ℕ) : eOk l p q Hp Hq t = Nat.ble (Nat.shiftLeft t 64) (eT l (nat_lit 6) (mkB p q Hp Hq)) := rfl

/-- a point of the box in the coordinates of the corners -/
lemma box_pt {p q Hp Hq : ℕ} (H0 : 0 < Hp) (H1 : 0 < Hq) (x : PQ) (h1 : |x.1 - (p : ℝ) / 2 ^ 40| ≤ (Hp : ℝ) / 2 ^ 40) (h2 : |x.2 - (q : ℝ) / 2 ^ 40| ≤ (Hq : ℝ) / 2 ^ 40) :
    ∃ s t : ℝ, |s| + |t| ≤ 1 ∧ pt ((p : ℝ) / 2 ^ 40, (q : ℝ) / 2 ^ 40) ((Hp : ℝ) / 2 ^ 40, (Hq : ℝ) / 2 ^ 40) ((Hp : ℝ) / 2 ^ 40, -((Hq : ℝ) / 2 ^ 40)) s t = x := by
  have hh0 : (0 : ℝ) < Hp := by exact_mod_cast H0
  have hh1 : (0 : ℝ) < Hq := by exact_mod_cast H1
  obtain ⟨u, hu⟩ : ∃ u, u = (x.1 - (p : ℝ) / 2 ^ 40) / ((Hp : ℝ) / 2 ^ 40) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = (x.2 - (q : ℝ) / 2 ^ 40) / ((Hq : ℝ) / 2 ^ 40) := ⟨_, rfl⟩
  have u1 : |u| ≤ 1 := by rw [hu, abs_div, abs_of_pos (by positivity : 0 < (Hp : ℝ) / 2 ^ 40), div_le_one (by positivity)]; exact h1
  have v1 : |v| ≤ 1 := by rw [hv, abs_div, abs_of_pos (by positivity : 0 < (Hq : ℝ) / 2 ^ 40), div_le_one (by positivity)]; exact h2
  have hu' : x.1 - (p : ℝ) / 2 ^ 40 = u * (Hp / 2 ^ 40) := by rw [hu]; field_simp
  have hv' : x.2 - (q : ℝ) / 2 ^ 40 = v * (Hq / 2 ^ 40) := by rw [hv]; field_simp
  refine ⟨(u + v) / 2, (u - v) / 2, ?_, ?_⟩
  · rw [abs_le] at u1 v1
    rcases abs_cases ((u + v) / 2) with ⟨a, _⟩ | ⟨a, _⟩ <;> rcases abs_cases ((u - v) / 2) with ⟨b, _⟩ | ⟨b, _⟩ <;> rw [a, b] <;> linarith [u1.1, u1.2, v1.1, v1.2]
  · ext
    · simp only [pt, Prod.fst_add]; linarith
    · simp only [pt, Prod.snd_add]; linarith

/-- **the lower bound of the excess on a box** -/
theorem eOk_sound {l : List ℕ} (hl : chain l 0) {p q Hp Hq t : ℕ} (hn : (p + Hp) ^ 2 + 3 * (q + Hq) ^ 2 ≤ 2 ^ 78) (hHp : Hp ≤ 2 ^ 35) (hHq : Hq ≤ 2 ^ 35) (H0 : 0 < Hp) (H1 : 0 < Hq)
    (par : (p + q) % 2 = 0) (par' : (Hp + Hq) % 2 = 0) (hok : eOk l p q Hp Hq t = true) (x : PQ) (h1 : |x.1 - (p : ℝ) / 2 ^ 40| ≤ (Hp : ℝ) / 2 ^ 40)
    (h2 : |x.2 - (q : ℝ) / 2 ^ 40| ≤ (Hq : ℝ) / 2 ^ 40) : (t : ℝ) / (3072 * 2 ^ 16) ≤ E x := by
  rw [eOk_eq, Nat.ble_eq] at hok
  have hp : p ≤ 2 ^ 41 := by nlinarith
  have hq : q ≤ 2 ^ 40 := by nlinarith
  have hb := mkB_ok hp hq hHp hHq par par'
  have near : Near' ((p : ℝ) / 2 ^ 40, (q : ℝ) / 2 ^ 40) ((Hp : ℝ) / 2 ^ 40, (Hq : ℝ) / 2 ^ 40) ((Hp : ℝ) / 2 ^ 40, -((Hq : ℝ) / 2 ^ 40)) := fun s t hst => by
    have hs : |s + t| ≤ 1 := (abs_add_le _ _).trans hst
    have ht : |s - t| ≤ 1 := (abs_sub _ _).trans hst
    have f : ∀ (a h : ℕ) (c : ℝ), |c| ≤ 1 → ((a : ℝ) / 2 ^ 40 + c * (h / 2 ^ 40)) ^ 2 ≤ (((a : ℝ) + h) / 2 ^ 40) ^ 2 := fun a h c hc => by
      refine sq_le_sq' ?_ ?_
      · have : (0 : ℝ) ≤ a / 2 ^ 40 := by positivity
        have : (0 : ℝ) ≤ h / 2 ^ 40 := by positivity
        rw [add_div]; nlinarith [(abs_le.1 hc).1]
      · have : (0 : ℝ) ≤ h / 2 ^ 40 := by positivity
        rw [add_div]; nlinarith [(abs_le.1 hc).2]
    have a := f p Hp _ hs
    have b := f q Hq _ ht
    have hn' : ((p : ℝ) + Hp) ^ 2 + 3 * ((q : ℝ) + Hq) ^ 2 ≤ 2 ^ 78 := by exact_mod_cast hn
    calc nsq _ = ((p : ℝ) / 2 ^ 40 + (s + t) * (Hp / 2 ^ 40)) ^ 2 + 3 * ((q : ℝ) / 2 ^ 40 + (s - t) * (Hq / 2 ^ 40)) ^ 2 := by simp only [nsq, pt, Prod.fst_add, Prod.snd_add]; ring
      _ ≤ (((p : ℝ) + Hp) / 2 ^ 40) ^ 2 + 3 * (((q : ℝ) + Hq) / 2 ^ 40) ^ 2 := by linarith
      _ = (((p : ℝ) + Hp) ^ 2 + 3 * ((q : ℝ) + Hq) ^ 2) / 2 ^ 80 := by ring
      _ ≤ 2 ^ 78 / 2 ^ 80 := by gcongr
      _ = 1 / 4 := by norm_num
  generalize mkB p q Hp Hq = bb at hb hok
  obtain ⟨s, u, hst, ex⟩ := box_pt H0 H1 x h1 h2
  have key := eT_le hl 6 hb near hst
  rw [ex] at key
  rw [shlE] at hok
  have hok' : (t : ℝ) * 2 ^ 64 ≤ (eT l 6 bb : ℝ) := by exact_mod_cast hok
  have es : ∑ i ∈ Finset.range 6, (E0 (rotL^[i] x) + E0 (refL (rotL^[i] x))) =
      (∑ i ∈ Finset.range 6, (volume.real (ESet (rotL^[i] x) ∩ Sec) + volume.real (ESet (refL (rotL^[i] x)) ∩ Sec))) * (3072 * 2 ^ 80) := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by unfold E0; ring
  have fin := (hok'.trans (key.trans_eq es)).trans (mul_le_mul_of_nonneg_right (sectors_le_E x) (by positivity : (0 : ℝ) ≤ 3072 * 2 ^ 80))
  rw [div_le_iff₀ (by positivity)]
  refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < 2 ^ 64)
  calc _ ≤ _ := fin
    _ = _ := by ring

end
end SigmaFourteen.PartI
