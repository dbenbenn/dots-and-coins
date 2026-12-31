import Solutions.Sigma15.SxE1
import Solutions.Sigma15.SxA3
import Solutions.Sigma15.SxD3
import Solutions.Sigma15.SxD5
import Solutions.Sigma15.NumZCC
/-!
# The string program: the strings of a bin
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Sx
open SigmaFifteen.Num hiding Fmt posE endP endOK
open SigmaFifteen.Num.Rg (Yof Pts nb)
open MeasureTheory SigmaFourteen Tile
open SigmaFifteen.NF (Fmt)
open SigmaFifteen.Pr (Fs FineOK Fine)

theorem regW_cases {n T w : ℕ} {sg : Bool} {nb : ℕ → ℕ → ℕ} {R : Array Rc} {A A' : Array ℕ} (h : regW n T w sg nb R A = (A', true)) : A' = halfs n T w sg n 0 A ∨ region n T w sg nb R A = (A', true) := by
  unfold regW at h
  split_ifs at h
  · exact Or.inl (congrArg Prod.fst h).symm
  · exact Or.inr h
/-- **One region**: a box that describes the point `E0 y`, `y` uniform in `R` -/
theorem reg_ok (hRec : SpecRec) {F : Fmt} (hF : F.OK) {tab : ℕ} (ht : TabOK tab) {C : Cell} (hC : C.OK) {cd : Cd} (hcd : Cd.of C = some cd) {R : Set PQ} {E0 : PQ → PQ} (hE0 : Measurable E0) {b : Box} (hb : LawOK R E0 b)
    {B : Bx} (hB : Bx.of b = some B) {w : ℕ} {σ : Bool} {Tq : ℕ} {X X' : Array ℕ} {a : ℝ → ℤ → ℝ} (hX : GX F X a) (h : reg tab (Tb.of tab) cd (Bd.of B C) F.n F.T w σ Tq X = (X', true)) :
    GX F X' fun p i => a p i + sgn σ * w * dN (nu R) F.n E0 (C.rr p) i := by
  obtain ⟨Ω, mΩ, μ, E, φ, S, hμ, hL, hS, he⟩ := hb
  obtain ⟨c1, c2, c3, c4⟩ := specCell C cd hcd
  generalize disks C = L at c2 c3 c4
  have hs : (recs tab (Tb.of tab) cd (Bd.of B C) Tq).size = L.length := by unfold recs; rw [Array.size_map, c2]
  unfold reg at h
  generalize (fun k q => match cd.ds[k]? with | some d => nbr d q | none => cd.ds.size : ℕ → ℕ → ℕ) = nx at c4 h
  rcases regW_cases h with h | h
  · subst h
    have := dN_unit μ F.n E
    refine (hX.halfs hF fun p i => this (C.rr p) i).congr fun p _ i => ?_
    rw [dN_law hL.meas, dN_law hE0, he]
  obtain rfl : X' = (region F.n F.T w σ nx (recs tab (Tb.of tab) cd (Bd.of B C) Tq) X).1 := (congrArg Prod.fst h).symm
  have h := congrArg Prod.snd h
  have := specRegion.{0} specArr F hF b C S Ω mΩ μ hμ E φ L _ (recs tab (Tb.of tab) cd (Bd.of B C) Tq) X a w σ hS hL hC c4 hs (fun k hk => by
    have hk' : k < cd.ds.size := by rw [c2]; exact hk
    have e : (recs tab (Tb.of tab) cd (Bd.of B C) Tq)[k]! = rec1 tab (Tb.of tab) cd.C (Bd.of B C) cd.ds[k] Tq := by
      unfold recs; rw [getElem!_pos _ k (by rw [Array.size_map]; exact hk'), Array.getElem_map]
    obtain ⟨idx, i1, i2⟩ := c3 k cd.ds[k] (Array.getElem?_eq_getElem hk')
    have i3 : L[k] = idx := by rw [List.getElem?_eq_getElem hk] at i1; exact Option.some.inj i1
    have m := c4.mem idx (i3 ▸ List.getElem_mem hk)
    rw [e, i3]
    exact hRec F hF tab b B C cd.C S idx L cd.ds[k] (Bd.of B C) Tq ht hS hB rfl hC c1 m.1 m.2 i2) hX h
  refine GX.congr this fun p _ i => ?_
  rw [dN_law hL.meas, dN_law hE0, he]

theorem pc_pos {tab ld : ℕ} (ht : TabOK tab) {P : Pc} (h : P.chk tab ld = true) : ∀ y ∈ P.R ld, 0 < y.1 := by
  intro y hy
  obtain ⟨u₀, u₁, lo, hi, h1, h2, -, h4, -⟩ := pc_bin h
  obtain ⟨-, -, -, u, hu, e⟩ := h1 hy
  have hl := (pc_ok ht h).1.lo y hy
  rw [e]
  have hp := Real.pi_pos
  have : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have : 0 < √(nsq y) := Real.sqrt_pos.2 (by linarith)
  simp only [circ]; positivity

/-- digits of the family of a larger set -/
theorem dig_sub {R G : Set PQ} (hR : MeasurableSet R) (h : R ⊆ G) (n : ℕ) (a : Fin 2) (r : ℝ) (x : ℝ) : dig (nu R) n (fam G a r) x = dig (nu R) n (fam R a r) x := by
  unfold dig
  congr 1; funext τ
  refine integral_congr_ae ?_
  filter_upwards [ProbabilityTheory.ae_cond_mem hR] with y hy
  simp only [fam, Set.indicator_of_mem hy, Set.indicator_of_mem (h hy)]

/-- the points for which `D` is between `0` and `1` -/
def GG1 : Set PQ := {y | 1 ≤ nsq y ∧ 0 < y.1}
theorem GG1_meas : MeasurableSet GG1 := by
  have h1 : Measurable fun y : PQ => nsq y := by unfold nsq; fun_prop
  have h2 : Measurable fun y : PQ => y.1 := by fun_prop
  exact (measurableSet_le measurable_const h1).inter (measurableSet_lt measurable_const h2)

/-- **The weights of the pieces**: the digits of a bin from those of its pieces -/
theorem mix_fam {tab ld : ℕ} (ht : TabOK tab) {R : Set PQ} {L : List Pc} {ew et : ℕ} (hc : ColOK R ld L ew et) (hP : ∀ P ∈ L, P.chk tab ld = true) (n : ℕ) (a : Fin 2) (r : ℝ) (i : ℤ) :
    let m := (L.map fun P => (P.w : ℝ) * dig (nu (P.R ld)) n (fam (P.R ld) a r) i).sum / 2 ^ 16; let d := dig (nu R) n (fam R a r) i
    |d - m| ≤ ew / 2 ^ 30 ∧ |d - m| ≤ et / 2 ^ 30 * m ∧ |d - m| ≤ et / 2 ^ 30 * (1 - m) := by
  intro m d
  have := hc.reg.isProbabilityMeasure
  have I := ind_fam GG1_meas (fun y hy => hy.1) a r
  have e1 : dig (nu R) n (fam GG1 a r) i = d := dig_sub hc.reg.meas (G := GG1) (fun y hy => ⟨hc.reg.lo y hy, hc.pos y hy⟩) n a r i
  have e2 : ∑ j : Fin L.length, ((L[j]).w : ℝ) / 2 ^ 16 * dig (nu ((L[j]).R ld)) n (fam GG1 a r) i = m := by
    have : ∀ P ∈ L, dig (nu (P.R ld)) n (fam GG1 a r) i = dig (nu (P.R ld)) n (fam (P.R ld) a r) i := fun P h =>
      have hr := (pc_ok ht (hP P h)).1
      dig_sub hr.meas (G := GG1) (fun y hy => ⟨hr.lo y hy, pc_pos ht (hP P h) y hy⟩) n a r i
    simp only [m]
    have o : ∀ f : Pc → ℝ, ∑ j : Fin L.length, f L[j] = (L.map f).sum := fun f => by
      rw [← List.sum_ofFn]; congr 1; exact List.ofFn_getElem_eq_map L f
    rw [o fun P => (P.w : ℝ) / 2 ^ 16 * dig (nu (P.R ld)) n (fam GG1 a r) i, div_eq_mul_inv, ← List.sum_map_mul_right]
    refine congrArg _ (List.map_congr_left fun P h => ?_)
    rw [this P h]; ring
  have hν : ∀ j : Fin L.length, IsProbabilityMeasure (nu ((L[j]).R ld)) := fun j => (hc.law _ (List.getElem_mem j.2)).1
  have M := hc.mean
  have k1 : |d - m| ≤ ew / 2 ^ 30 + 0 * m := by
    rw [← e1, ← e2]; exact dig_mixL (n := n) hν (α := ew / 2 ^ 30) (β := 0) (fun F h1 h2 => by simpa using (M F h1 h2).1) I i
  have k2 : |d - m| ≤ 0 + et / 2 ^ 30 * m := by
    rw [← e1, ← e2]; exact dig_mixL (n := n) hν (α := 0) (β := et / 2 ^ 30) (fun F h1 h2 => by simpa using (M F h1 h2).2.1) I i
  have k3 : |d - m| ≤ et / 2 ^ 30 + -(et / 2 ^ 30) * m := by
    rw [← e1, ← e2]; exact dig_mixL (n := n) hν (α := et / 2 ^ 30) (β := -(et / 2 ^ 30)) (fun F h1 h2 => ((M F h1 h2).2.2).trans (le_of_eq (by ring))) I i
  exact ⟨by linarith, by linarith, by linarith⟩
end SigmaFifteen.Sx
