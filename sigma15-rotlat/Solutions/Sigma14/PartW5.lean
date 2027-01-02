import Solutions.Sigma14.PartW4
import Solutions.Sigma14.PartJ1
/-!
# Moving cones: one cell of the table, blocks of cells
-/
set_option autoImplicit false
namespace SigmaFourteen.PartW
open MeasureTheory Set PartC1 PartC2 Check PartD PartG

noncomputable section
set_option maxRecDepth 20000

variable {x0 w1 w2 : PQ} {b : Bp}

theorem sec_ok (hb : GB b x0 w1 w2) (h a0 a1 a2 : ℕ) (k : K3) : Res x0 w1 w2 0 512 (Mov.sec b h a0 a1 a2 k) k a0 a1 a2 := by
  have e : Mov.sec b h a0 a1 a2 k = Mov.tv b (nat_lit 60) (lsb b.p0 b.q0) vc0 h a0 a1 a2 k := rfl
  rw [e, vc0_eq]
  exact tv_ok hb.bok _ _ 0 512 h a0 a1 a2 k (by norm_num) le_rfl hb.lsb

lemma sec_F (hb : GB b x0 w1 w2) (h a0 a1 a2 : ℕ) (k : K3) : ResF (fun s t => S0 (pt x0 w1 w2 s t)) 512 (Mov.sec b h a0 a1 a2 k) k a0 a1 a2 := by
  have v0 : vr 0 = 0 := by unfold vr; norm_num
  have v5 : vr 512 = 1 / 3 := by unfold vr; norm_num
  have e5 : ((512 : ℕ) : ℝ) - ((0 : ℕ) : ℝ) = 512 := by norm_num
  rcases sec_ok hb h a0 a1 a2 k with H | ⟨h', b0, b1, b2, f0, f1, f2, E, L, e0, e1, e2⟩
  · exact .inl H
  · rw [e5] at e0 e1 e2
    refine .inr ⟨h', b0, b1, b2, f0, f1, f2, E, fun s t hst => ?_, e0, e1, e2⟩
    have := L s t hst
    rw [v0, v5] at this
    exact this

lemma secs_succ (n : ℕ) (b : Bp) (h a0 a1 a2 : ℕ) (k : K3) : Mov.secs (n + 1) b h a0 a1 a2 k =
    Mov.sec b h a0 a1 a2 (fun h a0 a1 a2 => Mov.sec (refB b) h a0 a1 a2 (fun h a0 a1 a2 => Mov.secs n (rotB b) h a0 a1 a2 k)) := rfl

lemma secs_F : ∀ (n : ℕ) {b : Bp} {x0 w1 w2 : PQ} (_ : GB b x0 w1 w2) (h a0 a1 a2 : ℕ) (k : K3),
    ResF (fun s t => ∑ i ∈ Finset.range n, (S0 (rotL^[i] (pt x0 w1 w2 s t)) + S0 (refL (rotL^[i] (pt x0 w1 w2 s t))))) (n * 1024) (Mov.secs n b h a0 a1 a2 k) k a0 a1 a2
  | 0, b, x0, w1, w2, _, h, a0, a1, a2, k => .inr ⟨h, a0, a1, a2, 0, 0, 0, rfl, fun s t _ => by simp [af], by simp, by simp, by simp⟩
  | n + 1, b, x0, w1, w2, hb, h, a0, a1, a2, k => by
    rw [secs_succ]
    have := (sec_F hb h a0 a1 a2 (fun h a0 a1 a2 => Mov.sec (refB b) h a0 a1 a2 (fun h a0 a1 a2 => Mov.secs n (rotB b) h a0 a1 a2 k))).bind fun h a0 a1 a2 =>
      (sec_F hb.ref h a0 a1 a2 (fun h a0 a1 a2 => Mov.secs n (rotB b) h a0 a1 a2 k)).bind fun h a0 a1 a2 => secs_F n hb.rot h a0 a1 a2 k
    convert this using 1
    · funext s t
      simp only [Finset.sum_range_succ', ← refL_pt, ← rotL_pt, ← Function.iterate_succ_apply, Function.iterate_zero, id_eq]; ring
    · push_cast; ring

lemma cellOk_eq (p q Hp Hq e h : ℕ) : Mov.cellOk p q Hp Hq e h = Nat.beq (Mov.secs (nat_lit 6) (mkB p q Hp Hq) h (nat_lit 0) (nat_lit 0) (nat_lit 0) (fun _ a0 a1 a2 =>
    cnd (ent (Nat.shiftLeft (Nat.land e (nat_lit 16777215)) (nat_lit 64)) (Nat.mul (Nat.land (Nat.shiftRight e (nat_lit 24)) (nat_lit 1048575)) Hp) (Nat.mul (Nat.shiftRight e (nat_lit 44)) Hq)
      (Nat.shiftLeft Hp (nat_lit 19)) (Nat.shiftLeft Hq (nat_lit 19)) a0 a1 a2) (nat_lit 1) (nat_lit 0))) (nat_lit 1) := rfl

/-- **the soundness of the check of one cell** -/
theorem cellOk_ok {p q Hp Hq e h : ℕ} (hp : p ≤ 2 ^ 41) (hq : q ≤ 2 ^ 40) (hHp : Hp ≤ 2 ^ 35) (hHq : Hq ≤ 2 ^ 35) (H0 : 0 < Hp) (H1 : 0 < Hq) (par : (p + q) % 2 = 0) (par' : (Hp + Hq) % 2 = 0)
    (hok : Mov.cellOk p q Hp Hq e h = true) (x : PQ) (h1 : |x.1 - (p : ℝ) / 2 ^ 40| ≤ (Hp : ℝ) / 2 ^ 40) (h2 : |x.2 - (q : ℝ) / 2 ^ 40| ≤ (Hq : ℝ) / 2 ^ 40) :
    K x ≤ ((PartF.ta e : ℝ) + 2 ^ 8 * ((PartF.tb1 e : ℝ) - 2 ^ 19) * (x.1 - (p : ℝ) / 2 ^ 40) + 2 ^ 8 * ((PartF.tb2 e : ℝ) - 2 ^ 19) * (x.2 - (q : ℝ) / 2 ^ 40)) / (3072 * 2 ^ 16) := by
  rw [cellOk_eq] at hok
  have hok := Nat.eq_of_beq_eq_true hok
  have hb := mkB_ok hp hq hHp hHq par par'
  have ea : Nat.land e 16777215 = PartF.ta e := Nat.and_two_pow_sub_one_eq_mod e 24
  have eb : Nat.land (Nat.shiftRight e 24) 1048575 = PartF.tb1 e := by
    rw [show Nat.shiftRight e 24 = e / 2 ^ 24 from Nat.shiftRight_eq_div_pow _ _]; exact Nat.and_two_pow_sub_one_eq_mod _ 20
  have ec : Nat.shiftRight e 44 = PartF.tb2 e := Nat.shiftRight_eq_div_pow _ _
  rw [ea, eb, ec] at hok
  generalize mkB p q Hp Hq = bb at hb hok
  rcases secs_F 6 hb h 0 0 0 (fun _ a0 a1 a2 =>
    cnd (ent (Nat.shiftLeft (PartF.ta e) 64) (Nat.mul (PartF.tb1 e) Hp) (Nat.mul (PartF.tb2 e) Hq) (Nat.shiftLeft Hp 19) (Nat.shiftLeft Hq 19) a0 a1 a2) 1 0) with
    H | ⟨h', b0, b1, b2, f0, f1, f2, E, L, e0, e1, e2⟩
  · exfalso
    have := hok.symm.trans H
    exact absurd this (by unfold BIG; norm_num)
  have hent := cnd_one (E.symm.trans hok)
  clear hok E hb
  have hh0 : (0 : ℝ) < Hp := by exact_mod_cast H0
  have hh1 : (0 : ℝ) < Hq := by exact_mod_cast H1
  -- the coordinates
  obtain ⟨u, hu⟩ : ∃ u, u = (x.1 - (p : ℝ) / 2 ^ 40) / ((Hp : ℝ) / 2 ^ 40) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = (x.2 - (q : ℝ) / 2 ^ 40) / ((Hq : ℝ) / 2 ^ 40) := ⟨_, rfl⟩
  have u1 : |u| ≤ 1 := by rw [hu, abs_div, abs_of_pos (by positivity : 0 < (Hp : ℝ) / 2 ^ 40), div_le_one (by positivity)]; exact h1
  have v1 : |v| ≤ 1 := by rw [hv, abs_div, abs_of_pos (by positivity : 0 < (Hq : ℝ) / 2 ^ 40), div_le_one (by positivity)]; exact h2
  have hu' : x.1 - (p : ℝ) / 2 ^ 40 = u * (Hp / 2 ^ 40) := by rw [hu]; field_simp
  have hv' : x.2 - (q : ℝ) / 2 ^ 40 = v * (Hq / 2 ^ 40) := by rw [hv]; field_simp
  have hst : |(u + v) / 2| + |(u - v) / 2| ≤ 1 := by
    rw [abs_le] at u1 v1
    rcases abs_cases ((u + v) / 2) with ⟨a, _⟩ | ⟨a, _⟩ <;> rcases abs_cases ((u - v) / 2) with ⟨b, _⟩ | ⟨b, _⟩ <;> rw [a, b] <;> linarith [u1.1, u1.2, v1.1, v1.2]
  have ex : pt ((p : ℝ) / 2 ^ 40, (q : ℝ) / 2 ^ 40) ((Hp : ℝ) / 2 ^ 40, (Hq : ℝ) / 2 ^ 40) ((Hp : ℝ) / 2 ^ 40, -((Hq : ℝ) / 2 ^ 40)) ((u + v) / 2) ((u - v) / 2) = x := by
    ext
    · simp only [pt, Prod.fst_add]; linarith
    · simp only [pt, Prod.snd_add]; linarith
  have key := L _ _ hst
  beta_reduce at key
  rw [ex] at key
  have es : (∑ i ∈ Finset.range 6, (volume.real (KSet (rotL^[i] x) ∩ Sec) + volume.real (KSet (refL (rotL^[i] x)) ∩ Sec))) * (3072 * 2 ^ 80) =
      ∑ i ∈ Finset.range 6, (S0 (rotL^[i] x) + S0 (refL (rotL^[i] x))) := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by unfold S0; ring
  have e6 : ((6 : ℕ) : ℝ) * 1024 = 6144 := by norm_num
  rw [e6, Nat.cast_zero, sub_zero] at e0 e1 e2
  have fin := (mul_le_mul_of_nonneg_right (K_le_sectors x) (by positivity : (0 : ℝ) ≤ 3072 * 2 ^ 80)).trans ((es.trans_le key).trans (ent_real hent hst e0 e1 e2))
  rw [shlE, shlE, shlE] at fin
  rw [hu', hv', le_div_iff₀ (by positivity)]
  refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < 2 ^ 64)
  calc _ = K x * (3072 * 2 ^ 80) := by ring
    _ ≤ _ := fin
    _ = _ := by rw [show Nat.mul (PartF.tb1 e) Hp = PartF.tb1 e * Hp from rfl, show Nat.mul (PartF.tb2 e) Hq = PartF.tb2 e * Hq from rfl]; push_cast; ring

end
end SigmaFourteen.PartW

namespace SigmaFourteen.PartJ
open PartH PartW
noncomputable section
/-- the half sides of the cell -/
def vchk1 (R1 R2 rc p q Hp Hq e h : Nat) : Bool :=
  and2 (side R1 R2 p q Hp Hq) (and2 (and2 (Nat.ble p (nat_lit 2199023255552)) (Nat.ble q (nat_lit 1099511627776)))
    (and2 (Nat.beq rc (cellRec R1 R2 p q Hp Hq e)) (Mov.cellOk p q Hp Hq e h)))
/-- the check of a cell of the shortfall -/
def vchk (mp mq R1 R2 rc c : Nat) : Bool :=
  vchk1 R1 R2 rc (cP c) (cQ c) (Nat.add (fW c) mp) (Nat.add (Nat.shiftRight (fW c) (nat_lit 1)) mq) (Nat.land (Nat.shiftRight c (nat_lit 45)) M64) (Nat.shiftRight c (nat_lit 109))

/-- **the check of a cell of the shortfall** -/
theorem vchk_sound {ρ : ℝ} {mp mq R1 R2 : ℕ} (hρ1 : ρ * 2 ^ 46 ≤ R1) (hρ2 : ρ / √3 * 2 ^ 46 ≤ R2) (rc c : ℕ) (h : vchk mp mq R1 R2 rc c = true) : RecOK K ρ rc := by
  unfold vchk at h
  have he : Nat.land (Nat.shiftRight c 45) M64 < 2 ^ 64 := by rw [eM64]; exact Nat.mod_lt _ (by norm_num)
  generalize cP c = p at h
  generalize cQ c = q at h
  generalize Nat.add (fW c) mp = Hp at h
  generalize Nat.add (Nat.shiftRight (fW c) _) mq = Hq at h
  generalize Nat.land (Nat.shiftRight c 45) M64 = e at h he
  generalize Nat.shiftRight c 109 = hh at h
  unfold vchk1 at h
  rw [and2_iff, and2_iff, and2_iff, and2_iff] at h
  obtain ⟨s, ⟨hp, hq⟩, hr, ok⟩ := h
  obtain ⟨p1, p2, h1, h2, h3, h4, r1, r2⟩ := side_iff s
  have hp : p ≤ 2 ^ 41 := Nat.le_of_ble_eq_true hp
  have hq : q ≤ 2 ^ 40 := Nat.le_of_ble_eq_true hq
  rw [Nat.eq_of_beq_eq_true hr]
  exact recOK_cell hρ1 hρ2 hp hq (h1.trans (by norm_num)) (h2.trans (by norm_num)) r1 r2 he
    fun x x1 x2 => cellOk_ok hp hq h1 h2 h3 h4 p1 p2 ok x x1 x2

theorem vblk {ρ : ℝ} {mp mq R1 R2 : ℕ} (h1 : ρ * 2 ^ 46 ≤ R1) (h2 : R1 * R1 ≤ 3 * (R2 * R2)) {cs : List ℕ} {blk : ℕ}
    (h : bchk (vchk mp mq R1 R2) cs blk = true) : BOKr K ρ blk := bchk_sound (vchk_sound h1 (rho2 h1 h2)) cs blk h

end
end SigmaFourteen.PartJ
