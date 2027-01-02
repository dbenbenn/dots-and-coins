import Solutions.Sigma14.PartB18
import Mathlib.Data.Nat.Find
/-! Part B19: the certificate with integer rows, and the reduction of `Neg` to the rows of boxes. -/
namespace SigmaFourteen.PartB
open Finset

/-- the node interval of `x` (unit `2^-16`) -/
noncomputable def iv (NF : TabF) (NI : ℕ) (x : ℝ) : ℕ := by
  classical exact Nat.findGreatest (fun i => (NF i : ℝ) ≤ 65536 * x) (NI - 1)

theorem iv_eq {NF : TabF} {NI i : ℕ} (hm : ∀ i < NI, NF i < NF (i + 1)) (hi : i < NI) {x : ℝ} (h1 : NF i ≤ 65536 * x) (h2 : 65536 * x < NF (i + 1)) :
    iv NF NI x = i := by
  classical
  unfold iv
  have a := Nat.le_findGreatest (P := fun i => (NF i : ℝ) ≤ 65536 * x) (n := NI - 1) (by omega : i ≤ NI - 1) h1
  have b := Nat.findGreatest_spec (P := fun i => (NF i : ℝ) ≤ 65536 * x) (n := NI - 1) (by omega : i ≤ NI - 1) h1
  have c := Nat.findGreatest_le (P := fun i => (NF i : ℝ) ≤ 65536 * x) (NI - 1)
  refine le_antisymm ?_ a
  by_contra hlt
  have := nod_mono hm (i + 1) _ (by omega : i + 1 ≤ _) (by omega : Nat.findGreatest (fun i => (NF i : ℝ) ≤ 65536 * x) (NI - 1) ≤ NI)
  have : (NF (i + 1) : ℝ) ≤ NF (Nat.findGreatest (fun i => (NF i : ℝ) ≤ 65536 * x) (NI - 1)) := by exact_mod_cast this
  linarith

/-- linear interpolation of integer node values, in units `2^-6` -/
noncomputable def hat (NF : TabF) (NI : ℕ) (v : ℕ → ℤ) (x : ℝ) : ℝ :=
  ((1 - (65536 * x - NF (iv NF NI x)) / len NF (iv NF NI x)) * v (iv NF NI x) + (65536 * x - NF (iv NF NI x)) / len NF (iv NF NI x) * v (iv NF NI x + 1)) / 64

/-- the certificate of the integer rows `L m i r` and the constant row `kap` -/
noncomputable def icert (NF : TabF) (NI RR : ℕ) (L : ℕ → ℕ → ℕ → ℤ) (kap : ℕ → ℤ) : Cert where
  NM := 33
  R := RR
  φ m r x := hat NF NI (fun i => L m i r) x
  κ r := kap r / 64

def Gram (RR : ℕ) (L : ℕ → ℕ → ℕ → ℤ) (i j m : ℕ) : ℤ := ∑ r ∈ range RR, L m i r * L m j r

theorem hat_at {NF : TabF} {NI i : ℕ} (hm : ∀ i < NI, NF i < NF (i + 1)) (hi : i < NI) (v : ℕ → ℤ) {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ < len NF i) :
    hat NF NI v ((NF i + τ) / 65536) = ((1 - τ / len NF i) * v i + τ / len NF i * v (i + 1)) / 64 := by
  have hl : (len NF i : ℝ) = NF (i + 1) - NF i := by unfold len; rw [Nat.cast_sub (hm i hi).le]
  have e : 65536 * ((NF i + τ) / 65536) = NF i + τ := by ring
  have : iv NF NI ((NF i + τ) / 65536) = i := iv_eq hm hi (by rw [e]; linarith) (by rw [e]; linarith)
  unfold hat
  rw [this, e, add_sub_cancel_left]

theorem P_at {NF : TabF} {NI RR i j : ℕ} {L : ℕ → ℕ → ℕ → ℤ} {kap : ℕ → ℤ} (hm : ∀ i < NI, NF i < NF (i + 1)) (hi : i < NI) (hj : j < NI)
    {τ σ : ℝ} (h0 : 0 ≤ τ) (h1 : τ < len NF i) (h2 : 0 ≤ σ) (h3 : σ < len NF j) (u : ℝ) :
    638976 * (icert NF NI RR L kap).P ((NF i + τ) / 65536) ((NF j + σ) / 65536) u = angf (Gram RR L) NF i j (2 * τ) (2 * σ) u := by
  have l1 : (0:ℝ) < len NF i := by linarith
  have l2 : (0:ℝ) < len NF j := by linarith
  unfold Cert.P angf bil ply corn Gram icert
  simp only [hat_at hm hi _ h0 h1, hat_at hm hj _ h2 h3, add_zero, show 1 / 2 = 0 by norm_num, show 2 % 2 = 0 by norm_num,
    show 2 / 2 = 1 by norm_num, show 3 % 2 = 1 by norm_num]
  push_cast
  simp only [mul_sum, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun m _ => sum_congr rfl fun r _ => ?_
  change _ * ((_ : ℝ) * DT m 0 u) = _
  generalize DT m 0 u = d
  field_simp
  ring
end SigmaFourteen.PartB
