import Solutions.Sigma15.NumSpec2
import Solutions.Sigma15.NumPair4
/-!
# The integer checker: products of stored strings against a table
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Num
open MeasureTheory SigmaFourteen Finset Tile Ends Arcs Rule
theorem Fmt.OKs.okw {F : Fmt} (hF : F.OKs) : F.OKw ∧ F.w = 64 ∧ F.T = 4096 := by
  have h := hF.is
  have e1 : F.w = 64 := by rw [h]; rfl
  have e2 : F.T = 4096 := by rw [h]; rfl
  have e3 : F.BN = 2 ^ (64 * F.n) - 1 := by rw [h]; simp [mkFmtS, Nat.shiftLeft_eq]
  have e4 : F.J = (2 ^ (64 * F.n) - 1) / (2 ^ 64 - 1) := by rw [h]; simp [mkFmtS, Nat.shiftLeft_eq]
  refine ⟨⟨hF.n64, hF.n1536, by omega, by omega, by omega, by rw [e1]; exact e3, ?_⟩, e1, e2⟩
  rw [e4, e1]
  have := val_one_mul 64 F.n
  exact Nat.div_eq_of_eq_mul_left (by norm_num) (by omega)

/-- bounds of the lanes of derived strings -/
def Der.BdS (d : Der) (F : Fmt) : Prop := d.BdW F (2 ^ 15 + 1)
theorem deriveS_sound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Fmt} (hF : F.OKs) {s : S4} {f : ℝ → ℝ → Ω → ℝ}
    (hf : ∀ p ∈ Set.Icc (0 : ℝ) 1, Ind (f p)) (h3 : S4.small F s = true) (hs : s.Spec F fun p i => dig μ F.n (f p) i) :
    ((deriveS F s).strS F).Holds (Set.Icc 0 1) μ F.n f ∧ (deriveS F s).BdS F :=
  deriveS_soundW hF.okw.1 hf hF.okw.2.1 h3 hs
/-- lane `k mod n` of a table, without the offset `o`, in units of the products -/
def tabR (F : Fmt) (o t : ℕ) (k : ℤ) : ℝ := (lan F t k * F.T - o) / (2 ^ 8 * F.n * (F.T : ℝ) ^ 2)
/-- **All products of a pair of cells against the table**, at the distances `p`, `p'` and the angle `(k + g) / n`. The four numbers `t` are the table at the corners;
between them it is bilinear in the distances and linear in the angle. -/
theorem tabOK_sound {F : Fmt} (hF : F.OKs) (L : List (Coef × Der × Der)) (hL : ∀ x ∈ L, x.2.1.BdS F ∧ x.2.2.BdS F) (hup : (L.map fun x => x.1.up).sum ≤ 2 ^ 16)
    {o t00 t01 t10 t11 : ℕ} (ho : o ≤ 2 ^ 61)
    (ht : LaneBd F t00 (2 ^ 62) ∧ LaneBd F t01 (2 ^ 62) ∧ LaneBd F t10 (2 ^ 62) ∧ LaneBd F t11 (2 ^ 62))
    (h : tabOK F (prods F (L.map fun x => (x.1, (x.2.1, x.2.1.rev F), x.2.2, x.2.2.rev F)) Prods.zero) o t00 t01 t10 t11 = true) {u : ℝ} (hu : 0 ≤ u)
    (K : ℕ → ℝ) (hK : ∀ j (hj : j < L.length), (L[j]).1.For u (K j)) {p p' g : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hp' : p' ∈ Set.Icc (0 : ℝ) 1) (hg : g ∈ Set.Icc (0 : ℝ) 1) (k : ℤ) :
    ∑ j : Fin L.length, two F.n ((L[j]).2.1.strS F) ((L[j]).2.2.strS F) (K j) p p' k g ≤
      u * ((1 - p) * (1 - p') * ang (tabR F o t00) k g + (1 - p) * p' * ang (tabR F o t01) k g + p * (1 - p') * ang (tabR F o t10) k g + p * p' * ang (tabR F o t11) k g) := by
  have hF' := hF.okw.1
  have hTr : (0 : ℝ) < F.T := by exact_mod_cast hF'.T_pos
  have hnr : (0 : ℝ) < F.n := by have := hF.n64; exact_mod_cast (show 0 < F.n by omega)
  rcases hu.eq_or_lt with rfl | hu0
  · -- all coefficients vanish
    rw [zero_mul]
    refine (sum_eq_zero fun j _ => ?_).le
    have : K j = 0 := by
      rcases hK j j.2 with ⟨-, a, b⟩ | ⟨-, a, b⟩ <;> rw [mul_zero] at * <;> linarith
    rw [two, this]; simp
  have hd : ∀ x ∈ L, x.1.neg = true → x.1.dn ≤ x.1.up := by
    intro x hx hn
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    rcases hK j hj with ⟨e, -⟩ | ⟨-, a, b⟩
    · rw [hn] at e; cases e
    · exact_mod_cast le_of_mul_le_mul_right (a.trans b) hu0
  have I := ((Inv.zero hF').prods hF' le_rfl L hL).congr (fun q k => Nat.zero_add _) (fun q k => Nat.zero_add _) (fun k => Nat.zero_add _) (fun k => Nat.zero_add _)
  have bP : ∀ q k, (L.map fun x => PT.P F (cA q) (cB q) x k).sum ≤ 2 ^ 16 * (3072 * 2 ^ 24) := fun q k => list_le (fun x hx => PT.P_le hF' (hL x hx).1 (hL x hx).2 q k) hup
  have bN : ∀ q k, (L.map fun x => PT.N F (cA q) (cB q) x k).sum ≤ 2 ^ 16 * (3072 * 2 ^ 24) := fun q k => list_le (fun x hx => PT.N_le hF' (hL x hx).1 (hL x hx).2 (hd x hx) q k) hup
  have bL : ∀ k, (L.map fun x => PT.L F x k).sum ≤ 2 ^ 16 * (3072 * 1638400 * 2 ^ 12) := fun k => list_le (fun x hx => PT.L_le hF' (hL x hx).1 (hL x hx).2 k) hup
  have bC : ∀ k, (L.map fun x => PT.C F x k).sum ≤ 2 ^ 16 * (3073 * 2 ^ 30) := fun k => list_le (fun x hx => PT.C_le hF' le_rfl (hL x hx).1 (hL x hx).2 k) hup
  obtain ⟨t0, t1, t2, t3⟩ := ht
  simp only [tabOK, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
  have c0 := corner hF' I.p00 I.n00 I.l I.c (bP 0) (bN 0) bL bC ho t0 h0 k
  have c1 := corner hF' I.p01 I.n01 I.l I.c (bP 1) (bN 1) bL bC ho t1 h1 k
  have c2 := corner hF' I.p10 I.n10 I.l I.c (bP 2) (bN 2) bL bC ho t2 h2 k
  have c3 := corner hF' I.p11 I.n11 I.l I.c (bP 3) (bN 3) bL bC ho t3 h3 k
  have cr : ∀ {P L' C N t : ℕ}, 256 * P + 4 * L' + C + o ≤ t + 256 * N → (256 * (P : ℝ) - 256 * N + 4 * L' + C) ≤ t - o := fun {P L' C N t} h => by
    have : (256 * (P : ℝ) + 4 * L' + C + o) ≤ t + 256 * N := by exact_mod_cast h
    linarith
  have key : ∑ j : Fin L.length, two F.n ((L[j]).2.1.strS F) ((L[j]).2.2.strS F) (K j) p p' k g ≤
      ∑ j : Fin L.length, u / (2 ^ 8 * F.n * (F.T : ℝ) ^ 2) * wz p p' g (PT.z F L[j] k k) (PT.z F L[j] k (k + 1)) :=
    sum_le_sum fun j _ => two_le hF' L[j] hu (hK j j.2) hp hp' hg k
  refine key.trans ?_
  rw [← mul_sum, show ∑ j : Fin L.length, wz p p' g (PT.z F L[j] k k) (PT.z F L[j] k (k + 1)) = _ from
    Fin.sum_univ_fun_getElem L fun x : PT => wz p p' g (PT.z F x k k) (PT.z F x k (k + 1)), wz_sum]
  refine le_trans (mul_le_mul_of_nonneg_left (wz_mono hp hp' hg (t := fun q => ln F (![t00, t01, t10, t11] q) k - o) (t' := fun q => ln F (![t00, t01, t10, t11] q) (k + 1) - o)
    (fun | 0 => cr c0.1 | 1 => cr c1.1 | 2 => cr c2.1 | 3 => cr c3.1) (fun | 0 => cr c0.2 | 1 => cr c1.2 | 2 => cr c2.2 | 3 => cr c3.2)) (by positivity)) (le_of_eq ?_)
  have el : ∀ t j, lan F t j * F.T = ln F t j := fun t j => div_mul_cancel₀ _ hTr.ne'
  simp only [ang, tabR, el, wz, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring
/-- **One partner**: the means of the strings. -/
theorem lsum_eq {F : Fmt} (hF : F.OKs) {a M : ℕ} (hM : M ≤ 2 ^ 48) (h : LaneBd F a M) : (∑ i ∈ range F.n, lan F a i) = (lsum F a : ℝ) / F.T := by
  obtain ⟨hF', h64, -⟩ := hF.okw
  obtain ⟨f, rfl, hf⟩ := h
  rw [lsum_val hF' h64 (hM.trans (by norm_num)) hf, Nat.cast_sum, sum_div]
  refine sum_congr rfl fun i hi => ?_
  have hi := mem_range.1 hi
  rw [lan, Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast, val_lane (fun j hj => (hf j hj).trans_lt (by rw [h64]; omega)) hi]
end SigmaFifteen.Num
