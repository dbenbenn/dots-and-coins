import Solutions.Sigma15R.BesH
/-! # Scans of Bessel series: the data of the pair series, blocks of distances -/
set_option autoImplicit false
set_option maxRecDepth 100000
noncomputable section
namespace SigmaFifteen.Bes
open SigmaFourteen.Rotlat SigmaFifteen.FarR Finset

/-- the pair series with the coefficients `A` (`NM + 1` modes for each shell of `Ns`, unit `2^-24`) -/
def serA (NM : ℕ) (Ns : List ℕ) (A : Array ℤ) : List (ℕ × ℕ × ℝ) :=
  (List.range Ns.length).flatMap fun s => (List.range (NM + 1)).map fun m => (Ns.getD s 0, m, ((A[s * (NM + 1) + m]! : ℤ) : ℝ) / 2 ^ 24)

theorem getD_map_mkSh (Ns : List ℕ) {s : ℕ} (hs : s < Ns.length) : ((Ns.map mkSh).getD s default) = mkSh (Ns.getD s 0) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hs), List.getElem?_eq_getElem hs]; simp
theorem L2_mkPr (NM : ℕ) (Ns : List ℕ) (c0 : List ℤ) (c : Array (Array ℤ)) (z : ℕ) :
    L2 (mkPr NM Ns c0 c) (fun s m z => (c[z]!)[s * (NM + 1) + m]!) z = serA NM Ns c[z]! := by
  unfold L2 serA
  have e : (mkPr NM Ns c0 c).sh = Ns.map mkSh := rfl
  have e2 : (mkPr NM Ns c0 c).NM = NM := rfl
  rw [e, e2, List.length_map, List.flatMap_def, List.flatMap_def]; congr 1
  refine List.map_congr_left fun s hs => ?_
  rw [getD_map_mkSh Ns (List.mem_range.1 hs)]; rfl
theorem sum_lrN (f : ℕ → ℕ) (n : ℕ) : ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp
/-- `zipWith` of values at `0, …, n - 1` with a list -/
theorem zipWith_sum (f : ℕ → ℕ) (d : Sh → ℕ) (l : List Sh) : (List.zipWith (fun a s => a * d s) ((List.range l.length).map f) l).sum = ∑ s ∈ range l.length, f s * d (l.getD s default) := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih =>
    rw [List.length_append, List.length_singleton, List.range_succ, List.map_append, List.zipWith_append (by simp), List.sum_append, ih, sum_range_succ]
    congr 1
    · refine sum_congr rfl fun s hs => ?_
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (mem_range.1 hs)]
    · simp [List.getD_eq_getElem?_getD]

/-- `env2`, unit `2^-64` -/
structure EvR (P : Pr) (co : ℕ → ℕ → ℕ → ℤ) : Prop where
  ev : ∀ z < P.n, env2 (L2 P co z) ≤ ((P.ev.getD z 0 : ℕ) : ℝ) / 2 ^ 64

theorem L2_weight (P : Pr) (co : ℕ → ℕ → ℕ → ℤ) (z : ℕ) (K : ℕ → ℝ) :
    ((L2 P co z).map fun t => |t.2.2| * K t.1).sum = ∑ s ∈ range P.sh.length, (∑ m ∈ range (P.NM + 1), |(co s m z : ℝ)|) / 2 ^ 24 * K (P.sh.getD s default).N := by
  unfold L2; rw [sum_flat]
  refine sum_congr rfl fun s _ => ?_
  rw [List.map_map, sum_lr, sum_div, sum_mul]
  refine sum_congr rfl fun m _ => ?_
  simp only [Function.comp]; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 24)]

theorem mkPr_ok {NM : ℕ} {Ns : List ℕ} {c0 : List ℤ} {c : Array (Array ℤ)} (h : prOK NM Ns c0 c = true) :
    PrR (mkPr NM Ns c0 c) (fun s m z => (c[z]!)[s * (NM + 1) + m]!) (fun z => c0.getD z 0) ∧ EvR (mkPr NM Ns c0 c) (fun s m z => (c[z]!)[s * (NM + 1) + m]!) ∧ (mkPr NM Ns c0 c).dd.length = c.size := by
  unfold prOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have hs := shsOK_sound h3
  set P := mkPr NM Ns c0 c with hP
  set co : ℕ → ℕ → ℕ → ℤ := fun s m z => (c[z]!)[s * (NM + 1) + m]! with hco
  have eM : P.NM = NM := rfl
  have en : P.n = c.size := rfl
  have eS : P.sh = Ns.map mkSh := rfl
  have eL : P.sh.length = Ns.length := by rw [eS, List.length_map]
  set A : ℕ → ℕ → ℕ := fun z s => ∑ m ∈ range (NM + 1), (co s m z).natAbs with hA
  have sums : ∀ z, ((List.range Ns.length).map fun s => isum ((List.range (NM + 1)).map fun m => ((c[z]!)[s * (NM + 1) + m]!).natAbs)) = (List.range Ns.length).map (A z) := fun z => by
    refine List.map_congr_left fun s _ => ?_
    rw [isum_eq, sum_lrN]
  have Ar : ∀ z s, ((A z s : ℕ) : ℝ) = ∑ m ∈ range (NM + 1), |(co s m z : ℝ)| := fun z s => by
    simp only [hA]; push_cast; refine sum_congr rfl fun m _ => ?_
    have := natAbs_real (co s m z); push_cast at this; exact this
  have edd : P.dd = (List.range c.size).map fun z => (∑ s ∈ range Ns.length, A z s * (P.sh.getD s default).d) / 2 ^ 34 + 1 := by
    have : P.dd = ((List.range c.size).map fun z => (List.range Ns.length).map (A z)).map fun l => isum (List.zipWith (fun a (s : Sh) => a * s.d) l P.sh) / 2 ^ 34 + 1 := by
      simp only [hP, mkPr, sums]
    rw [this, List.map_map]; refine List.map_congr_left fun z _ => ?_
    simp only [Function.comp]; rw [isum_eq, ← eL, zipWith_sum]
  have eev : P.ev = (List.range c.size).map fun z => ∑ s ∈ range Ns.length, A z s * (P.sh.getD s default).g := by
    have : P.ev = ((List.range c.size).map fun z => (List.range Ns.length).map (A z)).map fun l => isum (List.zipWith (fun a (s : Sh) => a * s.g) l P.sh) := by
      simp only [hP, mkPr, sums]
    rw [this, List.map_map]; refine List.map_congr_left fun z _ => ?_
    simp only [Function.comp]; rw [isum_eq, ← eL, zipWith_sum]
  have eer : P.er = (List.range c.size).map fun z => (∑ s ∈ range Ns.length, A z s) * 3222 / 2 ^ 24 + 200 := by
    have : P.er = ((List.range c.size).map fun z => (List.range Ns.length).map (A z)).map fun l => isum l * 3222 / 2 ^ 24 + 200 := by
      simp only [hP, mkPr, sums]
    rw [this, List.map_map]; refine List.map_congr_left fun z _ => ?_
    simp only [Function.comp]; rw [isum_eq, sum_lrN]
  have small : ∀ z < c.size, ∑ s ∈ range Ns.length, A z s ≤ 2 ^ 34 := fun z hz => by
    have := List.all_eq_true.1 h4 z (List.mem_range.2 hz)
    rw [decide_eq_true_eq, sums, isum_eq, sum_lrN] at this; exact this
  have shg : ∀ s < Ns.length, ShR (P.sh.getD s default) := fun s hs' => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [eL]; exact hs')]; exact hs _ (List.getElem_mem _)
  have gt : ∀ (f : ℕ → ℕ) {z}, z < c.size → (((List.range c.size).map f).getD z 0) = f z := fun f z hz => by
    rw [List.getD_eq_getElem?_getD]; simp [hz]
  refine ⟨⟨h1, hs, ?_, ?_, ?_, ⟨_, eer, ?_⟩, ?_⟩, ⟨?_⟩, by rw [edd]; simp⟩
  · rw [eL]; simp only [hP, mkPr]
    refine List.map_congr_left fun s _ => List.map_congr_left fun m _ => ?_
    exact pack_eq _ _ _
  · intro m hm z hz
    rw [eL]
    have a : (∑ s ∈ range Ns.length, |co s m z| : ℤ) ≤ ((∑ s ∈ range Ns.length, A z s : ℕ) : ℤ) := by
      push_cast; refine sum_le_sum fun s _ => ?_
      have : (co s m z).natAbs ≤ A z s := single_le_sum (f := fun m => (co s m z).natAbs) (fun _ _ => Nat.zero_le _) (mem_range.2 (by rw [eM] at hm; omega))
      rw [Int.abs_eq_natAbs]; exact Int.ofNat_le.2 this
    exact a.trans (by exact_mod_cast small z hz)
  · show c0 = _
    rw [en, ← h2]
    refine List.ext_getElem (by simp) fun i h _ => ?_
    simp [List.getD_eq_getElem?_getD, h]
  · intro z hz
    rw [eL, eM, sum_comm]
    have b := div_up ((∑ s ∈ range Ns.length, A z s) * 3222) (2 ^ 24) (by positivity)
    have : (∑ s ∈ range Ns.length, ∑ m ∈ range (NM + 1), |(co s m z : ℝ)|) = ((∑ s ∈ range Ns.length, A z s : ℕ) : ℝ) := by
      rw [Nat.cast_sum]; exact sum_congr rfl fun s _ => (Ar z s).symm
    rw [this]
    set B := ∑ s ∈ range Ns.length, A z s
    have B0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
    push_cast at b ⊢
    set Q := ((B * 3222 / 2 ^ 24 : ℕ) : ℝ)
    rw [show (B : ℝ) / 2 ^ 24 * (3 / 10 ^ 6) + 61 / 2 ^ 30 = (B / 2 ^ 24 * (3 / 10 ^ 6) * 2 ^ 30 + 61) / 2 ^ 30 by ring]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    norm_num at b ⊢; linarith
  · intro z hz
    unfold sum2; rw [L2_weight, edd, gt _ hz, eL, eM]
    refine le_trans ?_ (div_up _ _ (by positivity))
    push_cast; rw [sum_div]
    refine sum_le_sum fun s hs' => ?_
    have k := (shg s (mem_range.1 hs')).KB_le
    have := Ar z s; simp only [hA] at this ⊢; push_cast at this ⊢; rw [this]
    calc _ ≤ (∑ m ∈ range (NM + 1), |(co s m z : ℝ)|) / 2 ^ 24 * ((P.sh.getD s default).d / 2 ^ 10) := mul_le_mul_of_nonneg_left k (by positivity)
      _ = _ := by ring
  · intro z hz
    unfold env2; rw [L2_weight P co z fun N => 8145 / 10000 / √(wn N), eev, gt _ hz, eL, eM]
    push_cast; rw [sum_div]
    refine sum_le_sum fun s hs' => ?_
    have k := (shg s (mem_range.1 hs')).g
    have := Ar z s; simp only [hA] at this ⊢; push_cast at this ⊢; rw [this]
    calc _ ≤ (∑ m ∈ range (NM + 1), |(co s m z : ℝ)|) / 2 ^ 24 * ((P.sh.getD s default).g / 2 ^ 40) := mul_le_mul_of_nonneg_left k (by positivity)
      _ = _ := by ring
end SigmaFifteen.Bes
