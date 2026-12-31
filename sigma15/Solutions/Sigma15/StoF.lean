import Solutions.Sigma15.Sto5
import Solutions.Sigma15.StoI
import Solutions.Sigma15.TriF
/-!
# Assembly for stored data

`R` is the stored pair table, `C` the certificate with the runs of S. `fineB` is decided once; the pair cells, the runs of S and the triangles come from many files.
The rule `q` and the bands `bd` are parameters.
-/
set_option autoImplicit false
open Real
namespace SigmaFifteen.Sto
open Tri Tri.K Num
/-- the checks of the data that need no large computation; `m` : numerator of the constant in units of `1 / 1000` -/
def fineB (Q : Tab) (I : Inp) (l : List Rn) (m : Int) : Bool :=
  (I.chk && decide (0 < I.c.NM) && okV I.X I.V l) && One.joined (l.map Rn.run) 0 1879048193 && Nat.beq Q.Y[0]! I.X[1]! && Nat.ble 15032385536 Q.Y[Q.Y.size - 1]! &&
  Nat.blt I.thr.toNat 4611686018427387904 && decide (m * 4294967296 ≤ 1000 * I.c0)
/-- `i` lies in one of the ranges -/
def coverB (l : List (Nat × Nat)) (m : Nat) : Bool := (List.range m).all fun i => Nat.beq i 0 || Nat.ble m (i + 1) || l.any fun r => Nat.ble r.1 i && Nat.blt i r.2
theorem coverB_ok {l : List (ℕ × ℕ)} {m : ℕ} (h : coverB l m = true) {f : ℕ → ℕ → Bool} (H : ∀ r ∈ l, f r.1 r.2 = true) :
    ∀ i, 1 ≤ i → i + 1 < m → ∃ i0 i1, i0 ≤ i ∧ i < i1 ∧ f i0 i1 = true := by
  intro i h1 h2
  have h := List.all_eq_true.1 h i (List.mem_range.2 (by omega))
  simp only [Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq, List.any_eq_true, Bool.and_eq_true, Nat.blt_eq] at h
  obtain (h | h) | ⟨r, hr, a, b⟩ := h
  · omega
  · omega
  · exact ⟨r.1, r.2, a, b, H r hr⟩
/-- **sigma ≥ 15 from stored data** -/
theorem fifteen_of_store {R : Raw} {I : Inp} {l : List Rn} (eY : I.Y = R.Y) (eo : I.oT = R.oT) {m : ℤ} (h : fineB R.tab I l m = true)
    {L : ℕ} {bd : ℕ → ℝ} {q : ℕ → Quad} (start : 1 ≤ bd 0) (mono : Monotone bd) (valid : ∀ j < L, (q j).Valid 15)
    (const : 10000 * √3 * (2 * (((15 : ℕ) : ℝ) - 1) / ((15 : ℕ) : ℝ) - Cterm L bd q) ≤ m / 1000)
    (one : ∀ r ∈ l, r.run.OK L bd q) (pair : ∀ c c', c' ≤ c → c + 1 < R.Y.size → Cell L bd q R.tab c c')
    (strip : ∀ c, c + 1 < R.Y.size → Strip L bd q R.tab c) (corner : Part L bd q R.tab 0 0 0 0 true true)
    {k0 : ℕ} {l0 l1 : List (ℕ × ℕ)} (c0 : coverB l0 I.X.size = true) (c1 : coverB l1 I.X.size = true)
    (tri0 : ∀ r ∈ l0, (dat R.tab I).run k0 r.1 r.2 = true) (tri1 : ∀ r ∈ l1, (dat R.tab I).runT k0 r.1 r.2 = true) : 15 ≤ BundoNakai.sigma := by
  simp only [fineB, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.blt_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hc, hn⟩, hV⟩, hj⟩, h0⟩, ht⟩, hT⟩, hm⟩ := h
  have G := I.chk_ok hc
  have hQ : R.tab.OK := R.tab_ok (eY ▸ G.incY)
  have cl : cells I.X R.tab.Y I.lT = true := by
    have := hc
    simp only [Inp.chk, Bool.and_eq_true] at this
    have := this.1.1.2
    rw [eY] at this; exact this
  have T := tok (lT := I.lT) hQ G.zero h0 G.incX cl
  change TOK I.X R.Y R.oT _ _ _ at T
  rw [← eY, ← eo] at T
  refine fifteen_of_runs (I := I) (l := l) T start mono valid (const.trans ?_) (fun r s θ a b c d e => pair_of_cells hQ pair strip corner ?_ r s θ a b c d e) one hj ?_ hT k0
    (coverB_ok c0 (f := fun a b => (dat R.tab I).run k0 a b) tri0) (coverB_ok c1 (f := fun a b => (dat R.tab I).runT k0 a b) tri1)
  · have : (m : ℝ) * 4294967296 ≤ 1000 * I.c0 := by exact_mod_cast hm
    rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; norm_num; linarith
  · unfold nd
    rw [le_div_iff₀ (by positivity)]
    have : (15032385536 : ℝ) ≤ (R.tab.Y[R.tab.Y.size - 1]! : ℕ) := by exact_mod_cast ht
    exact le_trans (le_of_eq (by norm_num)) this
  · simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨hc, hn⟩, hV⟩
end SigmaFifteen.Sto
#print axioms SigmaFifteen.Sto.fifteen_of_store
