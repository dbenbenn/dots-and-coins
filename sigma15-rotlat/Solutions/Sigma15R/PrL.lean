import Solutions.Sigma15R.PrE
import Solutions.Sigma15R.OneDir
/-! # Pairs: the thirteen discs of a partner

For `nsq x ≤ 2` only the lattice vectors with `nsq ≤ 12` matter (the next ones have `nsq ≥ 16`). `Pd` holds for the discs `x + off13 j` in any chart `g`. -/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.FarR
open MeasureTheory SigmaFourteen SigmaFifteen SigmaFifteen.One PartC1 OneB

/-- the thirteen lattice vectors of the program (order of `PrK.offA`) -/
def off13 (j : ℕ) : PQ := match j with
  | 0 => (0, 0) | 1 => (2, 0) | 2 => (-2, 0) | 3 => (1, 1) | 4 => (-1, 1) | 5 => (1, -1) | 6 => (-1, -1)
  | 7 => (3, 1) | 8 => (3, -1) | 9 => (-3, 1) | 10 => (-3, -1) | 11 => (0, 2) | _ => (0, -2)
theorem off13_lat (j : ℕ) : ∃ a b : ℤ, off13 j = latPt a b := by
  unfold off13; split
  · exact ⟨0, 0, by simp [latPt]⟩
  · exact ⟨1, 0, by simp [latPt]⟩
  · exact ⟨-1, 0, by simp [latPt]⟩
  · exact ⟨0, 1, by simp [latPt]⟩
  · exact ⟨-1, 1, by ext <;> simp [latPt] <;> norm_num⟩
  · exact ⟨1, -1, by ext <;> simp [latPt] <;> norm_num⟩
  · exact ⟨0, -1, by simp [latPt]⟩
  · exact ⟨1, 1, by ext <;> simp [latPt] <;> norm_num⟩
  · exact ⟨2, -1, by ext <;> simp [latPt] <;> norm_num⟩
  · exact ⟨-2, 1, by ext <;> simp [latPt] <;> norm_num⟩
  · exact ⟨-1, -1, by ext <;> simp [latPt] <;> norm_num⟩
  · exact ⟨-1, 2, by ext <;> simp [latPt] <;> norm_num⟩
  · exact ⟨1, -2, by ext <;> simp [latPt] <;> norm_num⟩
theorem lat13 (i j : ℤ) : 16 ≤ nsq (latPt i j) ∨ ∃ k < 13, latPt i j = off13 k := by
  by_cases h : 4 ≤ i ^ 2 + i * j + j ^ 2
  · left
    have h' : (4 : ℝ) ≤ (i : ℝ) ^ 2 + i * j + (j : ℝ) ^ 2 := by exact_mod_cast h
    unfold nsq latPt; simp only; nlinarith
  · right
    have h1 : i ^ 2 ≤ 4 := by nlinarith [sq_nonneg (i + 2 * j)]
    have h2 : j ^ 2 ≤ 4 := by nlinarith [sq_nonneg (j + 2 * i)]
    have i1 : -2 ≤ i := by nlinarith
    have i2 : i ≤ 2 := by nlinarith
    have j1 : -2 ≤ j := by nlinarith
    have j2 : j ≤ 2 := by nlinarith
    interval_cases i <;> interval_cases j <;> norm_num at h
    all_goals first | (refine ⟨0, by norm_num, ?_⟩; ext <;> simp [latPt, off13] <;> norm_num; done) | (refine ⟨1, by norm_num, ?_⟩; ext <;> simp [latPt, off13] <;> norm_num; done) | (refine ⟨2, by norm_num, ?_⟩; ext <;> simp [latPt, off13] <;> norm_num; done) | (refine ⟨3, by norm_num, ?_⟩; ext <;> simp [latPt, off13] <;> norm_num; done) | (refine ⟨4, by norm_num, ?_⟩; ext <;> simp [latPt, off13] <;> norm_num; done) | (refine ⟨5, by norm_num, ?_⟩; ext <;> simp [latPt, off13] <;> norm_num; done) | (refine ⟨6, by norm_num, ?_⟩; ext <;> simp [latPt, off13] <;> norm_num; done) | (refine ⟨7, by norm_num, ?_⟩; ext <;> simp [latPt, off13] <;> norm_num; done) | (refine ⟨8, by norm_num, ?_⟩; ext <;> simp [latPt, off13] <;> norm_num; done) | (refine ⟨9, by norm_num, ?_⟩; ext <;> simp [latPt, off13] <;> norm_num; done) | (refine ⟨10, by norm_num, ?_⟩; ext <;> simp [latPt, off13] <;> norm_num; done) | (refine ⟨11, by norm_num, ?_⟩; ext <;> simp [latPt, off13] <;> norm_num; done) | (refine ⟨12, by norm_num, ?_⟩; ext <;> simp [latPt, off13] <;> norm_num; done)
/-- lattice vectors with `nsq ≥ 16` do not matter when `nsq x ≤ 2` -/
theorem far16 {x y l : PQ} (hx : nsq x ≤ 2) (hy : nsq y < 4 / 3) (hl : 16 ≤ nsq l) : 2 * ip y (x + l) < nsq (x + l) := by
  have h : nsq l ≤ 3 * (nsq (x + l - y) + nsq y + nsq x) := by
    unfold nsq; simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
    nlinarith [sq_nonneg (x.1 + l.1 - y.1 - y.1), sq_nonneg (x.1 + l.1 - y.1 + x.1), sq_nonneg (y.1 + x.1), sq_nonneg (x.2 + l.2 - y.2 - y.2), sq_nonneg (x.2 + l.2 - y.2 + x.2), sq_nonneg (y.2 + x.2)]
  have e : nsq (x + l - y) = nsq (x + l) - 2 * ip y (x + l) + nsq y := by
    unfold nsq ip; simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]; ring
  linarith
theorem fN_zero13 {g : PQ → PQ} (hg : Sym g) {x : PQ} {s t : ℝ} (j : ℕ) (h : nsq (x + off13 j) ≤ s * aa g t (x + off13 j)) : fN (g x) (s, s * t) = 0 := by
  unfold fN; rw [if_neg]
  unfold W; simp only [Set.mem_ofPred_eq]
  rw [hg.forall_iff x (fun z => 2 * ip (s, s * t) z < nsq z)]
  intro H
  obtain ⟨a, b, e⟩ := off13_lat j
  have := H a b
  rw [← e, hg.nsq, ip_y] at this; linarith
theorem fM_one13 {g : PQ → PQ} (hg : Sym g) {x : PQ} (hx : nsq x ≤ 2) {s t : ℝ} (s0 : 0 ≤ s)
    (h : ∀ j < 13, aa g t (x + off13 j) ≤ √(1 + 3 * t ^ 2) * nsq (x + off13 j)) : fM (g x) (s, s * t) = 1 := by
  unfold fM; rw [if_pos]
  unfold WM; simp only [Set.mem_ofPred_eq]
  rw [hg.forall_iff x (fun z => 2 * ip (s, s * t) z ≤ √(nsq (s, s * t)) * nsq z)]
  intro i j
  have rp : 0 < √(1 + 3 * t ^ 2) := Real.sqrt_pos.2 (w_pos t)
  rw [sqrt_y s0, ip_y]
  suffices H : aa g t (x + latPt i j) ≤ √(1 + 3 * t ^ 2) * nsq (g (x + latPt i j)) by nlinarith
  rcases lat13 i j with k | ⟨m, k7, k⟩
  · have := far16 (x := g x) (y := ((√(1 + 3 * t ^ 2))⁻¹, (√(1 + 3 * t ^ 2))⁻¹ * t)) (l := g (latPt i j)) (by rwa [hg.nsq])
      (by rw [nsq_ray, inv_pow, Real.sq_sqrt (w_pos t).le, inv_mul_cancel₀ (w_pos t).ne']; norm_num) (by rwa [hg.nsq])
    rw [← hg.add, ip_y, inv_mul_eq_div, div_lt_iff₀ rp] at this
    linarith
  · rw [k, hg.nsq]; exact h m k7
theorem fM_zero13 {g : PQ → PQ} (hg : Sym g) {x : PQ} {s t : ℝ} (s0 : 0 < s) (j : ℕ) (h : √(1 + 3 * t ^ 2) * nsq (x + off13 j) < aa g t (x + off13 j)) : fM (g x) (s, s * t) = 0 := by
  unfold fM; rw [if_neg]
  unfold WM; simp only [Set.mem_ofPred_eq]
  rw [hg.forall_iff x (fun z => 2 * ip (s, s * t) z ≤ √(nsq (s, s * t)) * nsq z)]
  intro H
  obtain ⟨a, b, e⟩ := off13_lat j
  have := H a b
  rw [← e, hg.nsq, ip_y, sqrt_y s0.le] at this
  nlinarith

theorem aa_eq (g : PQ → PQ) (u : ℝ) (c : PQ) : aa g (u / 3) c = 2 * (g c).1 + u * (2 * (g c).2) := by unfold aa ip; ring
theorem rho_t (u : ℝ) : √(1 + 3 * (u / 3) ^ 2) = rho u := by unfold rho ww; congr 1; ring

/-- **the discs of a partner in a chart** -/
theorem pd13 {g : PQ → PQ} (hg : Sym g) {x : PQ} (hx : nsq x ≤ 2) :
    Pd (g x) (fun j => nsq (x + off13 j)) (fun j => 2 * (g (x + off13 j)).1) (fun j => 2 * (g (x + off13 j)).2) where
  n0 j _ := nsq_nonneg' _
  near j _ u s hs hf := by
    by_contra h; push Not at h
    have := fN_zero13 hg (t := u / 3) (s := s) j (by rw [aa_eq]; nlinarith)
    rw [this] at hf; norm_num at hf
  bad j _ u hF s hs := by
    refine fM_zero13 hg hs j ?_
    rw [aa_eq, rho_t]; unfold FF at hF; linarith
  good u h s hs := by
    refine fM_one13 hg hx hs.le fun j hj => ?_
    rw [aa_eq, rho_t]; have := h j hj; unfold FF at this; linarith
end SigmaFifteen.FarR
