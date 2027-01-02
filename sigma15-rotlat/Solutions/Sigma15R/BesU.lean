import Solutions.Sigma15R.Far
/-! # Far bounds for other cells of the near distance

The pairs and the scans may use unions or shifts of the cells of the certificate. `FarBounds` for the cells in use gives `FarBounds` for
the cells of the certificate if each of these is covered by cells in use with values at most its own. -/
set_option autoImplicit false
namespace SigmaFifteen.FarR

/-- the cells of the list with values at most `v` cover `[a, b]`; one pass, the cells in increasing order -/
def covG (b : ℕ) (v : ℤ) : List (ℕ × ℕ × ℤ) → ℕ → Bool
  | [], _ => false
  | d :: l, a => if d.1 ≤ a ∧ d.2.2 ≤ v then (if b ≤ d.2.1 then true else covG b v l (max a d.2.1)) else covG b v l a

theorem covG_sound {b : ℕ} {v : ℤ} : ∀ (l : List (ℕ × ℕ × ℤ)) (a : ℕ), covG b v l a = true → ∀ z : ℝ, (a : ℝ) / 2 ^ 28 ≤ z → z ≤ (b : ℝ) / 2 ^ 28 →
    ∃ d ∈ l, InCell d z ∧ d.2.2 ≤ v
  | [], _, h => by simp [covG] at h
  | d :: l, a, h => fun z h0 h1 => by
    unfold covG at h
    split_ifs at h with hc hb
    · exact ⟨d, List.mem_cons_self, ⟨le_trans (by gcongr; exact hc.1) h0, h1.trans (by gcongr)⟩, hc.2⟩
    · rcases le_total z ((d.2.1 : ℝ) / 2 ^ 28) with hz | hz
      · exact ⟨d, List.mem_cons_self, ⟨le_trans (by gcongr; exact hc.1) h0, hz⟩, hc.2⟩
      · obtain ⟨e, he, h⟩ := covG_sound l _ h z (by rw [Nat.cast_max]; rcases max_cases (a : ℝ) (d.2.1 : ℝ) with m | m <;> rw [m.1] <;> assumption) h1
        exact ⟨e, List.mem_cons_of_mem _ he, h⟩
    · obtain ⟨e, he, h⟩ := covG_sound l _ h z h0 h1
      exact ⟨e, List.mem_cons_of_mem _ he, h⟩

/-- every cell of `E` is covered by cells of `E'` with values at most its own -/
def covC (E' E : List (ℕ × ℕ × ℤ)) : Bool := E.all fun c => covG c.2.1 c.2.2 E' c.1

/-- **the far bounds for the cells `E`, `J` from those for cells `E'`, `J'` that cover them** -/
theorem FarBounds.cover {t1 t2 t3 B : ℤ} {E J E' J' : List (ℕ × ℕ × ℤ)} (h : FarBounds t1 t2 t3 B E' J') (hE : covC E' E = true) (hJ : covC J' J = true) :
    FarBounds t1 t2 t3 B E J where
  one1 := h.one1
  one2 := h.one2
  one3 := h.one3
  rem := h.rem
  pair c hc z hz r θ hr := by
    obtain ⟨d, hd, hi, hv⟩ := covG_sound _ _ (List.all_eq_true.1 hE c hc) z hz.1 hz.2
    exact (h.pair d hd z hi r θ hr).trans (by gcongr)
  two c hc z hz x y h1 h2 h3 := by
    obtain ⟨d, hd, hi, hv⟩ := covG_sound _ _ (List.all_eq_true.1 hJ c hc) z hz.1 hz.2
    exact (h.two d hd z hi x y h1 h2 h3).trans (by gcongr)
end SigmaFifteen.FarR
#print axioms SigmaFifteen.FarR.FarBounds.cover
