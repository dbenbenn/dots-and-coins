import Solutions.Sigma14.PartJ0
import Solutions.Sigma14.PartI1
/-!
# The records of the tables of affine bounds are correct

A cell of the table is one literal `k | i << 5 | j << 25 | e << 45 | hint << 109`; its box has the center `((2i+1) w, (2j+1) w / 2)` and the half sides
`w + mp`, `w / 2 + mq` with `w = 2^(39-k)`, units `2^-40`.  The record of the cell has the box shrunk by `R1`, `R2` (units `2^-46`), so that it holds on
the box widened by `ρ ≤ R1 / 2^46`.  A block is checked by one pass over the list of its cells (`bchk`).
-/
set_option autoImplicit false
namespace SigmaFourteen.PartJ
open PartH

noncomputable section

/-! ### The checker -/

def M5 : Nat := nat_lit 31
def M44 : Nat := nat_lit 17592186044415
/-- the record of the entry `e` with the center `p, q` and the half sides `Hp, Hq` (units `2^-40`), shrunk by `R1, R2` (units `2^-46`);
`H1 = 64 Hp - R1`, `H2 = 64 Hq - R2` -/
def recN (p q H1 H2 e : Nat) : Nat :=
  Nat.add (Nat.sub (Nat.add (Nat.shiftLeft (Nat.land e (nat_lit 16777215)) (nat_lit 46)) (Nat.shiftLeft (Nat.add H1 H2) (nat_lit 27)))
      (Nat.mul (nat_lit 256) (Nat.add (Nat.mul (Nat.land (Nat.shiftRight e (nat_lit 24)) M20) H1) (Nat.mul (Nat.shiftRight e (nat_lit 44)) H2))))
    (Nat.shiftLeft (Nat.add (Nat.shiftRight e (nat_lit 24))
      (Nat.shiftLeft (Nat.add (Nat.sub (Nat.add BY (Nat.mul (nat_lit 64) p)) H1)
        (Nat.shiftLeft (Nat.add (Nat.add (Nat.add BY (Nat.mul (nat_lit 64) p)) H1)
          (Nat.shiftLeft (Nat.add (Nat.sub (Nat.add BY (Nat.mul (nat_lit 64) q)) H2)
            (Nat.shiftLeft (Nat.add (Nat.add BY (Nat.mul (nat_lit 64) q)) H2) (nat_lit 60))) (nat_lit 60))) (nat_lit 60))) (nat_lit 40))) (nat_lit 96))
def cellRec (R1 R2 p q Hp Hq e : Nat) : Nat := recN p q (Nat.sub (Nat.mul (nat_lit 64) Hp) R1) (Nat.sub (Nat.mul (nat_lit 64) Hq) R2) e

def U35 : Nat := nat_lit 34359738368
/-- the side conditions of a cell -/
def side (R1 R2 p q Hp Hq : Nat) : Bool :=
  and2 (Nat.beq (Nat.land (Nat.add p q) (nat_lit 1)) (nat_lit 0)) (and2 (Nat.beq (Nat.land (Nat.add Hp Hq) (nat_lit 1)) (nat_lit 0))
    (and2 (Nat.ble Hp U35) (and2 (Nat.ble Hq U35) (and2 (Nat.ble (nat_lit 1) Hp) (and2 (Nat.ble (nat_lit 1) Hq)
      (and2 (Nat.ble R1 (Nat.mul (nat_lit 64) Hp)) (Nat.ble R2 (Nat.mul (nat_lit 64) Hq))))))))

def fI (c : Nat) : Nat := Nat.land (Nat.shiftRight c (nat_lit 5)) M20
def fJ (c : Nat) : Nat := Nat.land (Nat.shiftRight c (nat_lit 25)) M20
def fW (c : Nat) : Nat := Nat.shiftLeft (nat_lit 1) (Nat.sub (nat_lit 39) (Nat.land c M5))
def cP (c : Nat) : Nat := Nat.mul (Nat.add (Nat.mul (nat_lit 2) (fI c)) (nat_lit 1)) (fW c)
def cQ (c : Nat) : Nat := Nat.mul (Nat.add (Nat.mul (nat_lit 2) (fJ c)) (nat_lit 1)) (Nat.shiftRight (fW c) (nat_lit 1))

/-- the half sides of the cell -/
def kchk1 (R1 R2 rc p q Hp Hq e h : Nat) : Bool :=
  and2 (side R1 R2 p q Hp Hq) (and2 (and2 (Nat.ble p (nat_lit 2199023255552)) (Nat.ble q (nat_lit 1099511627776)))
    (and2 (Nat.beq rc (cellRec R1 R2 p q Hp Hq e)) (Check.cellOk p q Hp Hq e h)))
/-- the check of a cell of the shortfall -/
def kchk (mp mq R1 R2 rc c : Nat) : Bool :=
  kchk1 R1 R2 rc (cP c) (cQ c) (Nat.add (fW c) mp) (Nat.add (Nat.shiftRight (fW c) (nat_lit 1)) mq) (Nat.land (Nat.shiftRight c (nat_lit 45)) M64) (Nat.shiftRight c (nat_lit 109))

/-- the entry with slopes zero and constant `ta` -/
def e0 (ta : Nat) : Nat := Nat.add ta (nat_lit 9223380832947798016)
def echk1 (l : List ℕ) (C0 R1 R2 rc p q Hp Hq t : Nat) : Bool :=
  and2 (side R1 R2 p q Hp Hq) (and2 (and2 (Nat.ble (Nat.add (Nat.mul (Nat.add p Hp) (Nat.add p Hp)) (Nat.mul (nat_lit 3) (Nat.mul (Nat.add q Hq) (Nat.add q Hq)))) (nat_lit 302231454903657293676544))
      (Nat.ble C0 (nat_lit 16777215)))
    (and2 (Nat.beq rc (cellRec R1 R2 p q Hp Hq (e0 (Nat.sub C0 t)))) (PartI.eOk l p q Hp Hq t)))
/-- the record of the trivial bound `0 ≤ E` on the box `[-4, 4]²` -/
def triv (C0 R1 R2 : Nat) : Nat := cellRec R1 R2 (nat_lit 0) (nat_lit 0) (nat_lit 4398046511104) (nat_lit 4398046511104) (e0 C0)
/-- the check of a cell of the excess (the entry is the lower bound `t`, there is no hint); the literal `0` stands for the trivial record -/
def echk (l : List ℕ) (C0 mp mq R1 R2 rc c : Nat) : Bool :=
  @Bool.rec (fun _ => Bool) (echk1 l C0 R1 R2 rc (cP c) (cQ c) (Nat.add (fW c) mp) (Nat.add (Nat.shiftRight (fW c) (nat_lit 1)) mq) (Nat.shiftRight c (nat_lit 45)))
    (and2 (Nat.ble C0 (nat_lit 16777215)) (Nat.beq rc (triv C0 R1 R2))) (Nat.beq c (nat_lit 0))

/-- the records of the block `blk` belong to the cells `cs` -/
def bchk (chk : Nat → Nat → Bool) (cs : List Nat) : Nat → Bool :=
  @List.rec Nat (fun _ => Nat → Bool) (fun blk => Nat.beq blk (nat_lit 0))
    (fun c _ ih blk => and2 (chk (Nat.land blk M384) c) (ih (Nat.shiftRight blk (nat_lit 384)))) cs

/-! ### Soundness: blocks -/

/-- all records of a block are correct or empty -/
def BOKr (f : PQ → ℝ) (ρ : ℝ) (blk : ℕ) : Prop := ∀ i, trec blk i = 0 ∨ RecOK f ρ (trec blk i)

lemma trec_eq (blk i : ℕ) : trec blk i = blk / 2 ^ (i * 384) % 2 ^ 384 := by
  have a : Nat.shiftRight blk (i * 384) = blk / 2 ^ (i * 384) := Nat.shiftRight_eq_div_pow _ _
  have : trec blk i = Nat.land (Nat.shiftRight blk (i * 384)) M384 := rfl
  rw [this, a]; exact Nat.and_two_pow_sub_one_eq_mod _ 384

lemma bokr_zero (f : PQ → ℝ) (ρ : ℝ) : BOKr f ρ 0 := fun i => .inl (by rw [trec_eq, Nat.zero_div, Nat.zero_mod])

theorem bchk_sound {f : PQ → ℝ} {ρ : ℝ} {chk : ℕ → ℕ → Bool} (H : ∀ rc c, chk rc c = true → RecOK f ρ rc) :
    ∀ (cs : List ℕ) (blk : ℕ), bchk chk cs blk = true → BOKr f ρ blk
  | [], blk, h => by
    have : blk = 0 := Nat.eq_of_beq_eq_true h
    subst this; exact bokr_zero f ρ
  | c :: cs, blk, h => by
    have h' : and2 (chk (Nat.land blk M384) c) (bchk chk cs (Nat.shiftRight blk 384)) = true := h
    obtain ⟨a, b⟩ := and2_iff.1 h'
    have ih := bchk_sound H cs _ b
    intro i
    rcases i with _ | i
    · refine .inr ?_
      have e : trec blk 0 = Nat.land blk M384 := by
        rw [trec_eq, zero_mul, pow_zero, Nat.div_one]; exact (Nat.and_two_pow_sub_one_eq_mod _ 384).symm
      rw [e]; exact H _ _ a
    · have e : trec blk (i + 1) = trec (Nat.shiftRight blk 384) i := by
        have : Nat.shiftRight blk 384 = blk / 2 ^ 384 := Nat.shiftRight_eq_div_pow _ _
        rw [trec_eq, trec_eq, this, Nat.div_div_eq_div_mul, ← pow_add]; congr 3; omega
      rw [e]; exact ih i

/-- **a tree of correct blocks** -/
theorem blkOK_of {f : PQ → ℝ} {ρ : ℝ} {T : Tr} (h : AllLf (BOKr f ρ) T) : BlkOK f ρ T := fun b _ i _ => h.get b i

/-! ### Soundness: one record -/

/-- the bound of the entry `e` at the center `p, q` -/
def affE (e p q : ℕ) (x : PQ) : ℝ :=
  ((PartF.ta e : ℝ) + 2 ^ 8 * ((PartF.tb1 e : ℝ) - 2 ^ 19) * (x.1 - (p : ℝ) / 2 ^ 40) + 2 ^ 8 * ((PartF.tb2 e : ℝ) - 2 ^ 19) * (x.2 - (q : ℝ) / 2 ^ 40)) / (3072 * 2 ^ 16)

lemma eM20 (n : ℕ) : Nat.land n M20 = n % 2 ^ 20 := Nat.and_two_pow_sub_one_eq_mod _ 20
lemma eM64 (n : ℕ) : Nat.land n M64 = n % 2 ^ 64 := Nat.and_two_pow_sub_one_eq_mod _ 64
lemma eland1 (n : ℕ) : Nat.land n 1 = n % 2 := Nat.and_one_is_mod n

/-- the record as a sum of its fields -/
lemma recN_eq (p q H1 H2 e : ℕ) : recN p q H1 H2 e = (PartF.ta e * 2 ^ 46 + (H1 + H2) * 2 ^ 27 - 256 * (PartF.tb1 e * H1 + PartF.tb2 e * H2)) +
    (e / 2 ^ 24 + ((BY + 64 * p - H1) + ((BY + 64 * p + H1) + ((BY + 64 * q - H2) + (BY + 64 * q + H2) * 2 ^ 60) * 2 ^ 60) * 2 ^ 60) * 2 ^ 40) * 2 ^ 96 := by
  have a1 : Nat.land e 16777215 = PartF.ta e := Nat.and_two_pow_sub_one_eq_mod e 24
  have a2 : Nat.shiftRight e 24 = e / 2 ^ 24 := Nat.shiftRight_eq_div_pow _ _
  have a3 : Nat.shiftRight e 44 = PartF.tb2 e := Nat.shiftRight_eq_div_pow _ _
  have a4 : Nat.land (e / 2 ^ 24) M20 = PartF.tb1 e := eM20 _
  have s : ∀ n m : ℕ, Nat.shiftLeft n m = n * 2 ^ m := fun n m => Nat.shiftLeft_eq _ _
  unfold recN
  rw [a1, a2, a3, a4]
  simp only [s]
  rfl

lemma fields {W a l1 h1 l2 h2 : ℕ} (hW : W < 2 ^ 96) (ha : a < 2 ^ 40) (b1 : l1 < 2 ^ 60) (b2 : h1 < 2 ^ 60) (b3 : l2 < 2 ^ 60) :
    let rc := W + (a + (l1 + (h1 + (l2 + h2 * 2 ^ 60) * 2 ^ 60) * 2 ^ 60) * 2 ^ 40) * 2 ^ 96
    rW rc = W ∧ rb1 rc = a % 2 ^ 20 ∧ rb2 rc = a / 2 ^ 20 ∧ rl1 rc = l1 ∧ rh1 rc = h1 ∧ rl2 rc = l2 ∧ rh2 rc = h2 := by
  intro rc
  have step : ∀ (x y k : ℕ), x < 2 ^ k → (x + y * 2 ^ k) / 2 ^ k = y := fun x y k h => by
    rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt h, zero_add]
  have stepm : ∀ (x y k : ℕ), x < 2 ^ k → (x + y * 2 ^ k) % 2 ^ k = x := fun x y k h => by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h]
  have d1 : rc / 2 ^ 96 = a + (l1 + (h1 + (l2 + h2 * 2 ^ 60) * 2 ^ 60) * 2 ^ 60) * 2 ^ 40 := step _ _ _ hW
  have d2 : rc / 2 ^ 136 = l1 + (h1 + (l2 + h2 * 2 ^ 60) * 2 ^ 60) * 2 ^ 60 := by
    rw [show 136 = 96 + 40 from rfl, pow_add, ← Nat.div_div_eq_div_mul, d1, step _ _ _ ha]
  have d3 : rc / 2 ^ 196 = h1 + (l2 + h2 * 2 ^ 60) * 2 ^ 60 := by
    rw [show 196 = 136 + 60 from rfl, pow_add, ← Nat.div_div_eq_div_mul, d2, step _ _ _ b1]
  have d4 : rc / 2 ^ 256 = l2 + h2 * 2 ^ 60 := by
    rw [show 256 = 196 + 60 from rfl, pow_add, ← Nat.div_div_eq_div_mul, d3, step _ _ _ b2]
  have d5 : rc / 2 ^ 316 = h2 := by
    rw [show 316 = 256 + 60 from rfl, pow_add, ← Nat.div_div_eq_div_mul, d4, step _ _ _ b3]
  refine ⟨stepm _ _ _ hW, ?_, ?_, ?_, ?_, ?_, d5⟩
  · unfold rb1; rw [d1]; omega
  · unfold rb2; rw [show 116 = 96 + 20 from rfl, pow_add, ← Nat.div_div_eq_div_mul, d1]; omega
  · unfold rl1; rw [d2, stepm _ _ _ b1]
  · unfold rh1; rw [d3, stepm _ _ _ b2]
  · unfold rl2; rw [d4, stepm _ _ _ b3]

lemma eBY : BY = 192 * 2 ^ 46 := rfl

/-- **a record of a correct entry is correct** -/
theorem recOK_cell {f : PQ → ℝ} {ρ : ℝ} {R1 R2 p q Hp Hq e : ℕ} (hρ1 : ρ * 2 ^ 46 ≤ R1) (hρ2 : ρ / √3 * 2 ^ 46 ≤ R2)
    (hp : p ≤ 2 ^ 41) (hq : q ≤ 2 ^ 40) (hHp : Hp ≤ 2 ^ 42) (hHq : Hq ≤ 2 ^ 42) (hR1 : R1 ≤ 64 * Hp) (hR2 : R2 ≤ 64 * Hq) (he : e < 2 ^ 64)
    (H : ∀ x : PQ, |x.1 - (p : ℝ) / 2 ^ 40| ≤ (Hp : ℝ) / 2 ^ 40 → |x.2 - (q : ℝ) / 2 ^ 40| ≤ (Hq : ℝ) / 2 ^ 40 → f x ≤ affE e p q x) :
    RecOK f ρ (cellRec R1 R2 p q Hp Hq e) := by
  have e0 : cellRec R1 R2 p q Hp Hq e = recN p q (64 * Hp - R1) (64 * Hq - R2) e := rfl
  obtain ⟨H1, hH1⟩ : ∃ n, n = 64 * Hp - R1 := ⟨_, rfl⟩
  obtain ⟨H2, hH2⟩ : ∃ n, n = 64 * Hq - R2 := ⟨_, rfl⟩
  have k1 : H1 + R1 = 64 * Hp := by omega
  have k2 : H2 + R2 = 64 * Hq := by omega
  have l1 : H1 ≤ 2 ^ 48 := by omega
  have l2 : H2 ≤ 2 ^ 48 := by omega
  rw [e0, ← hH1, ← hH2, recN_eq]
  have ta : PartF.ta e < 2 ^ 24 := Nat.mod_lt _ (by norm_num)
  obtain ⟨W, hW⟩ : ∃ W, W = PartF.ta e * 2 ^ 46 + (H1 + H2) * 2 ^ 27 - 256 * (PartF.tb1 e * H1 + PartF.tb2 e * H2) := ⟨_, rfl⟩
  have hW1 : W < 2 ^ 96 := by omega
  have hW2 : PartF.ta e * 2 ^ 46 + (H1 + H2) * 2 ^ 27 ≤ W + 256 * (PartF.tb1 e * H1 + PartF.tb2 e * H2) := by omega
  rw [← hW]
  have eB := eBY
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := fields (W := W) (a := e / 2 ^ 24) (l1 := BY + 64 * p - H1) (h1 := BY + 64 * p + H1) (l2 := BY + 64 * q - H2) (h2 := BY + 64 * q + H2)
    hW1 (by omega) (by omega) (by omega) (by omega)
  have f3' : e / 2 ^ 24 / 2 ^ 20 = PartF.tb2 e := by rw [Nat.div_div_eq_div_mul, ← pow_add]; rfl
  rw [f3'] at f3
  intro x x1 x2 x3 x4
  rw [f1, f2, f3, f4, f6]
  rw [f4] at x1
  rw [f5] at x2
  rw [f6] at x3
  rw [f7] at x4
  have cB : ((BY : ℕ) : ℝ) = 192 * 2 ^ 46 := by rw [eB]; norm_num
  have c1 : ((BY + 64 * p - H1 : ℕ) : ℝ) = 192 * 2 ^ 46 + 64 * p - H1 := by rw [Nat.cast_sub (by omega)]; push_cast; rw [cB]
  have c2 : ((BY + 64 * q - H2 : ℕ) : ℝ) = 192 * 2 ^ 46 + 64 * q - H2 := by rw [Nat.cast_sub (by omega)]; push_cast; rw [cB]
  have c3 : ((BY + 64 * p + H1 : ℕ) : ℝ) = 192 * 2 ^ 46 + 64 * p + H1 := by push_cast; rw [cB]
  have c4 : ((BY + 64 * q + H2 : ℕ) : ℝ) = 192 * 2 ^ 46 + 64 * q + H2 := by push_cast; rw [cB]
  rw [c1] at x1 ⊢
  rw [c3] at x2
  rw [c2] at x3 ⊢
  rw [c4] at x4
  have k1' : (H1 : ℝ) + R1 = 64 * Hp := by exact_mod_cast k1
  have k2' : (H2 : ℝ) + R2 = 64 * Hq := by exact_mod_cast k2
  have hW' : (PartF.ta e : ℝ) * 2 ^ 46 + (H1 + H2) * 2 ^ 27 ≤ W + 256 * (PartF.tb1 e * H1 + PartF.tb2 e * H2) := by exact_mod_cast hW2
  change f x ≤ ((W : ℝ) + 256 * (((PartF.tb1 e : ℝ) - 2 ^ 19) * _ + _)) / _
  clear f1 f2 f3 f4 f5 f6 f7 hW hW1 hW2 e0 hH1 hH2 eB cB c1 c2 c3 c4
  generalize ρ / √3 = ρ' at *
  norm_num at x1 x2 x3 x4 hρ1 hρ2
  refine (H x ?_ ?_).trans ?_
  · rw [abs_le]; norm_num; constructor <;> linarith
  · rw [abs_le]; norm_num; constructor <;> linarith
  · unfold affE
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : ∀ A B D : ℝ, 0 ≤ D → A * 2 ^ 46 ≤ B → A * (2 ^ 46 * D) ≤ B * D := fun A B D hD h => by
      calc _ = A * 2 ^ 46 * D := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h hD
    refine this _ _ _ (by positivity) ?_
    refine le_of_sub_nonneg (le_trans (sub_nonneg.2 hW') (le_of_eq ?_))
    ring

/-! ### Soundness: the checks -/

lemma side_iff {R1 R2 p q Hp Hq : ℕ} (h : side R1 R2 p q Hp Hq = true) : (p + q) % 2 = 0 ∧ (Hp + Hq) % 2 = 0 ∧ Hp ≤ 2 ^ 35 ∧ Hq ≤ 2 ^ 35 ∧ 0 < Hp ∧ 0 < Hq ∧
    R1 ≤ 64 * Hp ∧ R2 ≤ 64 * Hq := by
  unfold side at h
  simp only [and2_iff] at h
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := h
  have a1 : Nat.land (p + q) 1 = 0 := Nat.eq_of_beq_eq_true a1
  have a2 : Nat.land (Hp + Hq) 1 = 0 := Nat.eq_of_beq_eq_true a2
  rw [eland1] at a1 a2
  exact ⟨a1, a2, Nat.le_of_ble_eq_true a3, Nat.le_of_ble_eq_true a4, Nat.le_of_ble_eq_true a5, Nat.le_of_ble_eq_true a6, Nat.le_of_ble_eq_true a7, Nat.le_of_ble_eq_true a8⟩

/-- **the check of a cell of the shortfall** -/
theorem kchk_sound {ρ : ℝ} {mp mq R1 R2 : ℕ} (hρ1 : ρ * 2 ^ 46 ≤ R1) (hρ2 : ρ / √3 * 2 ^ 46 ≤ R2) (rc c : ℕ) (h : kchk mp mq R1 R2 rc c = true) : RecOK K ρ rc := by
  unfold kchk at h
  have he : Nat.land (Nat.shiftRight c 45) M64 < 2 ^ 64 := by rw [eM64]; exact Nat.mod_lt _ (by norm_num)
  generalize cP c = p at h
  generalize cQ c = q at h
  generalize Nat.add (fW c) mp = Hp at h
  generalize Nat.add (Nat.shiftRight (fW c) _) mq = Hq at h
  generalize Nat.land (Nat.shiftRight c 45) M64 = e at h he
  generalize Nat.shiftRight c 109 = hh at h
  unfold kchk1 at h
  rw [and2_iff, and2_iff, and2_iff, and2_iff] at h
  obtain ⟨s, ⟨hp, hq⟩, hr, ok⟩ := h
  obtain ⟨p1, p2, h1, h2, h3, h4, r1, r2⟩ := side_iff s
  have hp : p ≤ 2 ^ 41 := Nat.le_of_ble_eq_true hp
  have hq : q ≤ 2 ^ 40 := Nat.le_of_ble_eq_true hq
  rw [Nat.eq_of_beq_eq_true hr]
  exact recOK_cell hρ1 hρ2 hp hq (h1.trans (by norm_num)) (h2.trans (by norm_num)) r1 r2 he
    fun x x1 x2 => PartG.cellOk_sound hp hq h1 h2 h3 h4 p1 p2 ok x x1 x2

lemma e0_eq (a : ℕ) : e0 a = a + 9223380832947798016 := rfl
lemma e0_fields {a : ℕ} (h : a < 2 ^ 24) : e0 a < 2 ^ 64 ∧ PartF.ta (e0 a) = a ∧ PartF.tb1 (e0 a) = 2 ^ 19 ∧ PartF.tb2 (e0 a) = 2 ^ 19 := by
  rw [e0_eq]; unfold PartF.ta PartF.tb1 PartF.tb2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

lemma affE_e0 {a : ℕ} (h : a < 2 ^ 24) (p q : ℕ) (x : PQ) : affE (e0 a) p q x = (a : ℝ) / (3072 * 2 ^ 16) := by
  obtain ⟨_, a1, a2, a3⟩ := e0_fields h
  unfold affE
  rw [a1, a2, a3]; push_cast; ring

/-- **the check of a cell of the excess**: `C0` is the constant in units `1 / (3072 * 2^16)` -/
theorem echk_sound {ρ : ℝ} {l : List ℕ} (hl : PartI.chain l 0) {C0 mp mq R1 R2 : ℕ} (hρ1 : ρ * 2 ^ 46 ≤ R1) (hρ2 : ρ / √3 * 2 ^ 46 ≤ R2)
    (hR1 : R1 ≤ 2 ^ 48) (hR2 : R2 ≤ 2 ^ 48) (rc c : ℕ) (h : echk l C0 mp mq R1 R2 rc c = true) : RecOK (fun x => (C0 : ℝ) / (3072 * 2 ^ 16) - E x) ρ rc := by
  unfold echk at h
  rcases Bool.eq_false_or_eq_true (Nat.beq c 0) with hc | hc <;> rw [hc] at h
  · have h' : and2 (Nat.ble C0 16777215) (Nat.beq rc (triv C0 R1 R2)) = true := h
    obtain ⟨a, b⟩ := and2_iff.1 h'
    have a : C0 ≤ 16777215 := Nat.le_of_ble_eq_true a
    have a : C0 < 2 ^ 24 := by omega
    rw [Nat.eq_of_beq_eq_true b]
    refine recOK_cell hρ1 hρ2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hR1.trans (by norm_num)) (hR2.trans (by norm_num)) (e0_fields a).1 fun x _ _ => ?_
    rw [affE_e0 a]
    have := PartA2.E_nonneg x
    beta_reduce
    linarith
  · have h' : echk1 l C0 R1 R2 rc (cP c) (cQ c) (Nat.add (fW c) mp) (Nat.add (Nat.shiftRight (fW c) 1) mq) (Nat.shiftRight c 45) = true := h
    clear h
    generalize cP c = p at h'
    generalize cQ c = q at h'
    generalize Nat.add (fW c) mp = Hp at h'
    generalize Nat.add (Nat.shiftRight (fW c) _) mq = Hq at h'
    generalize Nat.shiftRight c 45 = t at h'
    unfold echk1 at h'
    rw [and2_iff, and2_iff, and2_iff, and2_iff] at h'
    obtain ⟨s, ⟨hn, hC⟩, hr, ok⟩ := h'
    obtain ⟨p1, p2, h1, h2, h3, h4, r1, r2⟩ := side_iff s
    have hn : (p + Hp) * (p + Hp) + 3 * ((q + Hq) * (q + Hq)) ≤ 302231454903657293676544 := Nat.le_of_ble_eq_true hn
    have hn : (p + Hp) ^ 2 + 3 * (q + Hq) ^ 2 ≤ 2 ^ 78 := by rw [sq, sq]; exact hn.trans (by norm_num)
    have hC : C0 ≤ 16777215 := Nat.le_of_ble_eq_true hC
    have hD : C0 - t < 2 ^ 24 := by omega
    have hp : p ≤ 2 ^ 41 := by nlinarith
    have hq : q ≤ 2 ^ 40 := by nlinarith
    rw [Nat.eq_of_beq_eq_true hr]
    refine recOK_cell hρ1 hρ2 hp hq (h1.trans (by norm_num)) (h2.trans (by norm_num)) r1 r2 (e0_fields hD).1 fun x x1 x2 => ?_
    have key := PartI.eOk_sound hl hn h1 h2 h3 h4 p1 p2 ok x x1 x2
    change _ ≤ affE (e0 (C0 - t)) p q x
    rw [affE_e0 hD]
    have : (C0 : ℝ) - t ≤ ((C0 - t : ℕ) : ℝ) := by
      have : C0 ≤ (C0 - t) + t := by omega
      have : (C0 : ℝ) ≤ ((C0 - t : ℕ) : ℝ) + t := by exact_mod_cast this
      linarith
    have g : ((C0 : ℝ) - t) / (3072 * 2 ^ 16) ≤ ((C0 - t : ℕ) : ℝ) / (3072 * 2 ^ 16) := by gcongr
    rw [sub_div] at g
    beta_reduce
    linarith

/-! ### Soundness: the blocks -/

/-- the hypotheses on `ρ` from exact numbers: `R1 = ⌈ρ 2^46⌉`, `3 R2² ≥ (ρ 2^46)²` -/
lemma rho2 {ρ : ℝ} {R1 R2 : ℕ} (h : ρ * 2 ^ 46 ≤ R1) (h2 : R1 * R1 ≤ 3 * (R2 * R2)) : ρ / √3 * 2 ^ 46 ≤ R2 := by
  have p : (0 : ℝ) < √3 := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ p]
  refine h.trans (le_of_sq_le_sq ?_ (by positivity) |> fun h => h)
  · have : (R1 : ℝ) * R1 ≤ 3 * (R2 * R2) := by exact_mod_cast h2
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; nlinarith

theorem kblk {ρ : ℝ} {mp mq R1 R2 : ℕ} (h1 : ρ * 2 ^ 46 ≤ R1) (h2 : R1 * R1 ≤ 3 * (R2 * R2)) {cs : List ℕ} {blk : ℕ}
    (h : bchk (kchk mp mq R1 R2) cs blk = true) : BOKr K ρ blk := bchk_sound (kchk_sound h1 (rho2 h1 h2)) cs blk h

theorem eblk {ρ : ℝ} {l : List ℕ} (hl : PartI.chain l 0) {C0 mp mq R1 R2 : ℕ} (h1 : ρ * 2 ^ 46 ≤ R1) (h2 : R1 * R1 ≤ 3 * (R2 * R2)) (h3 : R1 ≤ 2 ^ 48) (h4 : R2 ≤ 2 ^ 48)
    {cs : List ℕ} {blk : ℕ} (h : bchk (echk l C0 mp mq R1 R2) cs blk = true) : BOKr (fun x => (C0 : ℝ) / (3072 * 2 ^ 16) - E x) ρ blk :=
  bchk_sound (echk_sound hl h1 (rho2 h1 h2) h3 h4) cs blk h

/-- the directions of the lower bounds of the excess -/
def cuts : List ℕ := [nat_lit 212, nat_lit 232, nat_lit 252, nat_lit 272, nat_lit 292, nat_lit 312, nat_lit 332, nat_lit 352, nat_lit 372, nat_lit 392, nat_lit 412, nat_lit 432, nat_lit 452,
  nat_lit 472, nat_lit 492, nat_lit 512]
lemma cuts_ok : PartI.chain cuts 0 := by unfold cuts; simp only [PartI.chain]; norm_num

end
end SigmaFourteen.PartJ
