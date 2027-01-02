import Solutions.Sigma15R.OneNdDef
/-! # One far partner: semantics of the program, part A (the twelve frames) -/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.FarR.OneB
open SigmaFourteen SigmaFifteen PartC1

/-- the map of the frame `k` -/
def gF (k : ℕ) : PQ → PQ := if k < 6 then rotL^[k] else refL ∘ rotL^[k - 6]
theorem sym_gF (k : ℕ) : Sym (gF k) := by
  unfold gF; split
  · exact sym_rotL.iterate k
  · exact sym_refL.comp (sym_rotL.iterate _)

def fr0 : Fr := ⟨I64.c 0 _, I64.c 0 _, I64.c 0 _, I64.c 0 _⟩
/-- the integers of a frame -/
def frI (k : ℕ) : ℤ × ℤ × ℤ × ℤ := let F := frs.getD k fr0; (F.A1.z, F.B1.z, F.A2.z, F.B2.z)

theorem frI_eq : ∀ k < 12, frI k = [(2048, 0, 0, 2), (1024, -1, 3072, 1), (-1024, -1, 3072, -1), (-2048, 0, 0, -2), (-1024, 1, -3072, -1), (1024, 1, -3072, 1),
    (2048, 0, 0, -2), (1024, 1, 3072, -1), (-1024, 1, 3072, 1), (-2048, 0, 0, 2), (-1024, -1, -3072, 1), (1024, -1, -3072, -1)].getD k 0 := by decide

theorem rot_it (k : ℕ) (c : PQ) : rotL^[k] c = match k % 6 with
    | 0 => c | 1 => ((c.1 + 3 * c.2) / 2, (c.2 - c.1) / 2) | 2 => ((-c.1 + 3 * c.2) / 2, (-c.1 - c.2) / 2)
    | 3 => (-c.1, -c.2) | 4 => ((-c.1 - 3 * c.2) / 2, (c.1 - c.2) / 2) | _ => ((c.1 - 3 * c.2) / 2, (c.1 + c.2) / 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    have : k % 6 < 6 := Nat.mod_lt _ (by norm_num)
    have e : (k + 1) % 6 = (k % 6 + 1) % 6 := by omega
    rw [e]
    interval_cases h : k % 6 <;> simp only [rotL] <;> ext <;> simp <;> ring

/-- **the direction of the frame**: `2 (v, g c)` with the integers of the frame, `t = j / 3072` -/
theorem aa_frame {k : ℕ} (hk : k < 12) (t : ℝ) (c : PQ) :
    aa (gF k) t c = (((frI k).1 + (frI k).2.1 * (3072 * t)) * c.1 + ((frI k).2.2.1 + (frI k).2.2.2 * (3072 * t)) * c.2) / 1024 := by
  rw [frI_eq k hk]; unfold aa gF
  interval_cases k <;> simp [rot_it, rotL, SigmaFourteen.ip, refL] <;> ring
end SigmaFifteen.FarR.OneB
