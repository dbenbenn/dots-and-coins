import Solutions.Sigma14.PartB29
/-! Part B30: small lemmas used by the generated modules. -/
namespace SigmaFourteen.PartB

theorem stp {P : ℕ → Prop} {n : ℕ} (h : ∀ j < n, P j) (hn : P n) : ∀ j < n + 1, P j := fun j hj => by
  rcases Nat.lt_succ_iff_lt_or_eq.1 hj with g | rfl
  · exact h j g
  · exact hn
theorem stp0 {P : ℕ → Prop} : ∀ j < 0, P j := fun j hj => absurd hj (Nat.not_lt_zero j)
/-- glue a block of `m` facts from `n` on -/
theorem blk {P : ℕ → Prop} {n m : ℕ} (h : ∀ j < n, P j) (hn : ∀ j < m, P (j + n)) : ∀ j < n + m, P j := fun j hj => by
  rcases Nat.lt_or_ge j n with g | g
  · exact h j g
  · have := hn (j - n) (by omega); rwa [Nat.sub_add_cancel g] at this

/-- a row without separate boxes -/
theorem rowOK0 (D : Dat) {i j k0 : ℕ} {l : List ℕ} (h : row D.TG D.WF D.RF D.NF D.CF D.SF D.BF D.PF D.KC 0 i j k0 l = true) : D.RowOK i j :=
  ⟨0, k0, l, h, fun t => Or.inl (by unfold bw; change Nat.land (0 >>> _) _ = 0; rw [Nat.zero_shiftRight]; exact Nat.zero_and _)⟩

/-- the boxes from the number `t0` on up to `t1` -/
def Dat.Boxes (D : Dat) (i j AS t1 : ℕ) : Prop := ∀ t < t1, ∃ h, boxA D.TG D.WF D.RF D.NF D.SF D.BF D.PF D.KC i j (bw AS t) h = true
theorem boxes_add (D : Dat) {i j AS t0 : ℕ} {l : List ℕ} (h0 : D.Boxes i j AS t0) (h : boxG (boxA D.TG D.WF D.RF D.NF D.SF D.BF D.PF D.KC i j) AS l t0 = true) : D.Boxes i j AS (t0 + l.length) := by
  intro t ht
  rcases Nat.lt_or_ge t t0 with g | g
  · exact h0 t g
  · exact boxG_sound l t0 h t g ht
theorem rowOK1 (D : Dat) {i j k0 AS T : ℕ} {l : List ℕ} (h : row D.TG D.WF D.RF D.NF D.CF D.SF D.BF D.PF D.KC AS i j k0 l = true) (hA : Nat.beq (Nat.shiftRight AS (Nat.mul 86 T)) 0 = true)
    (hB : D.Boxes i j AS T) : D.RowOK i j :=
  ⟨AS, k0, l, h, fun t => by
    rcases Nat.lt_or_ge t T with g | g
    · exact Or.inr (hB t g)
    · refine Or.inl (bw_zero (T := T) ?_ g)
      have hA : AS >>> (86 * T) = 0 := Nat.eq_of_beq_eq_true hA
      rw [shr] at hA
      exact (Nat.div_eq_zero_iff_lt (by positivity)).1 hA⟩

theorem wt_of {PG PL : ℕ} (h : allB 33 (fun m => and' (Nat.beq (Nat.mul 105 (lan PG m)) (Nat.mul (Nat.mul m m) (Nat.mul (Nat.sub (Nat.mul m m) 1) (Nat.mul (Nat.sub (Nat.mul m m) 4) (Nat.sub (Nat.mul m m) 9)))))
    (Nat.beq (lan PL m) (Nat.mul (Nat.mul m m) (Nat.mul m m)))) = true) : wtok PG PL := fun m hm => by
  obtain ⟨a, b⟩ := and'_iff.1 (allB_iff h m hm)
  exact ⟨Nat.eq_of_beq_eq_true a, Nat.eq_of_beq_eq_true b⟩
theorem mb_of {f : ℕ → ℕ → Bool} {n : ℕ} (h : allB n (fun i => allB (Nat.add i 1) (fun j => f i j)) = true) : ∀ i < n, ∀ j ≤ i, f i j = true := fun i hi j hj =>
  allB_iff (allB_iff h i hi) j (Nat.lt_succ_of_le hj)

theorem allB_of {f : ℕ → Bool} : ∀ {n : ℕ}, (∀ p < n, f p = true) → allB n f = true
  | 0, _ => rfl
  | n + 1, h => and'_iff.2 ⟨h n (Nat.lt_succ_self n), allB_of fun p hp => h p (Nat.lt_succ_of_lt hp)⟩
/-- the checks of a node interval, with the pieces checked separately -/
theorem side_of {XC GC EC : TabF} {NC K E Al Be PA PB m D S B P H l00 l01 l11 n0 n1 n : ℕ}
    (h : and' (Nat.blt 0 n) (and' (Nat.blt n 8192) (and' (Nat.ble D 1482910) (and' (Nat.beq (dl72 P (Nat.sub (Nat.mul 2 n) 1)) D)
      (and' (Nat.beq (Nat.shiftRight S (Nat.mul 144 n)) 0) (and' (Nat.beq (Nat.shiftRight B (Nat.mul 144 n)) 0) (Nat.beq (Nat.shiftRight P (Nat.mul 144 n)) 0)))))) = true)
    (hp : ∀ p < n, pcok XC GC EC NC K E Al Be PA PB m D S B P l00 l01 l11 n0 n1 p (Nat.land (lan H p) 4294967295) (Nat.shiftRight (lan H p) 32) = true) :
    sideok XC GC EC NC K E Al Be PA PB m D S B P H l00 l01 l11 n0 n1 n = true := by
  obtain ⟨h1, h⟩ := and'_iff.1 h
  obtain ⟨h2, h⟩ := and'_iff.1 h
  obtain ⟨h3, h⟩ := and'_iff.1 h
  obtain ⟨h4, h⟩ := and'_iff.1 h
  obtain ⟨h5, h⟩ := and'_iff.1 h
  obtain ⟨h6, h7⟩ := and'_iff.1 h
  exact and'_iff.2 ⟨h1, and'_iff.2 ⟨h2, and'_iff.2 ⟨h3, and'_iff.2 ⟨h4, and'_iff.2 ⟨h5, and'_iff.2 ⟨h6, and'_iff.2 ⟨h7, allB_of hp⟩⟩⟩⟩⟩⟩⟩
end SigmaFourteen.PartB
