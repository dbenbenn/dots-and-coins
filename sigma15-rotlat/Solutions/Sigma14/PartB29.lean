import Solutions.Sigma14.PartB28
/-! Part B29: `Neg` from the kernel checks. -/
namespace SigmaFourteen.PartB
open Finset

def hcell (H p : ℕ) : ℕ := Nat.land (lan H p) 4294967295
def hlay (H p : ℕ) : ℕ := Nat.shiftRight (lan H p) 32
/-- start of the piece `p` -/
def xpc (P p : ℕ) : ℕ := dl (Nat.shiftLeft P 72) (2 * p)
theorem xpc_succ (P p : ℕ) : xpc P (p + 1) = dl P (2 * p + 1) := dl_shl P (2 * p + 1)

theorem sideok_sound {XC GC EC : TabF} {NC K E Al Be PA PB lam m D S B P H l00 l01 l11 n0 n1 n : ℕ} {q : ℝ → ℝ} (L : LayOK K E Al Be PA PB lam)
    (h : sideok XC GC EC NC K E Al Be PA PB m D S B P H l00 l01 l11 n0 n1 n = true)
    (hq : ∀ a c : ℝ, 0 < D → c = D - a → q (a / D) * D ^ 2 = c ^ 2 * (50331648 - l00) + 2 * a * c * (50331648 - l01) + a ^ 2 * (50331648 - l11) + 2 * D * (c * (n0 - 2 ^ 30) + a * (n1 - 2 ^ 30))) :
    0 < D ∧ n < 8192 ∧ Pcs S B P n D (xpc P) (fun p => (GC (hcell H p) : ℤ) - 2 ^ 32) (fun p => EC (hcell H p)) q (ily K E lam).A (ily K E lam).B ∧
      ∀ p < n, hcell H p < NC ∧ XC (hcell H p) ≤ m + xpc P p ∧ m + xpc P (p + 1) ≤ XC (hcell H p + 1) := by
  obtain ⟨h1, h⟩ := and'_iff.1 h
  obtain ⟨h2, h⟩ := and'_iff.1 h
  obtain ⟨h3, h⟩ := and'_iff.1 h
  obtain ⟨h4, h⟩ := and'_iff.1 h
  obtain ⟨h5, h⟩ := and'_iff.1 h
  obtain ⟨h6, h⟩ := and'_iff.1 h
  obtain ⟨h7, h⟩ := and'_iff.1 h
  have h1 : 0 < n := Nat.le_of_ble_eq_true h1
  have h2 : n < 8192 := Nat.le_of_ble_eq_true h2
  have h4 : dl72 P (2 * n - 1) = D := Nat.eq_of_beq_eq_true h4
  rw [dl72_eq] at h4
  have F : ∀ p < n, dl P (2 * p) < dl P (2 * p + 1) ∧ dl P (2 * p + 1) ≤ D ∧ hcell H p < NC ∧ hlay H p < K ∧ XC (hcell H p) ≤ m + dl P (2 * p) ∧ m + dl P (2 * p + 1) ≤ XC (hcell H p + 1) ∧
      lan E (hlay H p) ≤ EC (hcell H p) ∧ EC (hcell H p) ≤ lan E (hlay H p + 1) ∧ xpc P p = dl P (2 * p) ∧
      sok D l00 l01 l11 n0 n1 (GC (hcell H p)) (lan PA (hlay H p) + lan Al (hlay H p) * (EC (hcell H p) - lan E (hlay H p))) (dl S (2 * p)) (dl P (2 * p)) (D - dl P (2 * p)) = true ∧
      sok D l00 l01 l11 n0 n1 (GC (hcell H p)) (lan PA (hlay H p) + lan Al (hlay H p) * (EC (hcell H p) - lan E (hlay H p))) (dl S (2 * p + 1)) (dl P (2 * p + 1)) (D - dl P (2 * p + 1)) = true ∧
      319488 * (lan PB (hlay H p) + lan Be (hlay H p) * (EC (hcell H p) - lan E (hlay H p))) ≤ dl B (2 * p) * 23616552960 ∧
      319488 * (lan PB (hlay H p) + lan Be (hlay H p) * (EC (hcell H p) - lan E (hlay H p))) ≤ dl B (2 * p + 1) * 23616552960 ∧
      dl S (2 * p) < 1152921504606846976 ∧ dl S (2 * p + 1) < 1152921504606846976 ∧ dl B (2 * p) < 288230376151711744 ∧ dl B (2 * p + 1) < 288230376151711744 := by
    intro p hp
    have h := allB_iff h p hp
    change pcok XC GC EC NC K E Al Be PA PB m D S B P l00 l01 l11 n0 n1 p (hcell H p) (hlay H p) = true at h
    generalize hcell H p = c at *
    generalize hlay H p = k at *
    obtain ⟨c1, h⟩ := and'_iff.1 h
    obtain ⟨c2, h⟩ := and'_iff.1 h
    obtain ⟨c3, h⟩ := and'_iff.1 h
    obtain ⟨c4, h⟩ := and'_iff.1 h
    obtain ⟨c5, h⟩ := and'_iff.1 h
    obtain ⟨c6, h⟩ := and'_iff.1 h
    obtain ⟨c7, h⟩ := and'_iff.1 h
    obtain ⟨c8, h⟩ := and'_iff.1 h
    obtain ⟨c9, h⟩ := and'_iff.1 h
    obtain ⟨d1, h⟩ := and'_iff.1 h
    obtain ⟨d2, h⟩ := and'_iff.1 h
    obtain ⟨d3, h⟩ := and'_iff.1 h
    obtain ⟨d4, h⟩ := and'_iff.1 h
    obtain ⟨d5, h⟩ := and'_iff.1 h
    obtain ⟨d6, h⟩ := and'_iff.1 h
    obtain ⟨d7, d8⟩ := and'_iff.1 h
    simp only [dl72_eq] at c1 c2 c5 c6 c9 d1 d2 d3 d4 d5 d6 d7 d8
    exact ⟨Nat.le_of_ble_eq_true c1, Nat.le_of_ble_eq_true c2, Nat.le_of_ble_eq_true c3, Nat.le_of_ble_eq_true c4, Nat.le_of_ble_eq_true c5, Nat.le_of_ble_eq_true c6,
      Nat.le_of_ble_eq_true c7, Nat.le_of_ble_eq_true c8, Nat.eq_of_beq_eq_true c9, d1, d2, Nat.le_of_ble_eq_true d3, Nat.le_of_ble_eq_true d4,
      Nat.le_of_ble_eq_true d5, Nat.le_of_ble_eq_true d6, Nat.le_of_ble_eq_true d7, Nat.le_of_ble_eq_true d8⟩
  have hD : 0 < D := by obtain ⟨a, b, -⟩ := F 0 h1; omega
  have lanes : ∀ i, i < 2 * n → ∃ p < n, i = 2 * p ∨ i = 2 * p + 1 := fun i hi => ⟨i / 2, by omega, by omega⟩
  have fin : ∀ p < n, ∀ {sl a : ℕ}, a ≤ D →
      sok D l00 l01 l11 n0 n1 (GC (hcell H p)) (lan PA (hlay H p) + lan Al (hlay H p) * (EC (hcell H p) - lan E (hlay H p))) sl a (D - a) = true →
      2 ^ 45 + (53248 * ((((GC (hcell H p) : ℤ) - 2 ^ 32 : ℤ) : ℝ) - (ily K E lam).A (EC (hcell H p))) + 13 * q (a / D)) ≤ sl := by
    intro p hp sl a ha h
    obtain ⟨-, -, -, f1, -, -, f2, f3, -⟩ := F p hp
    have := sok_sound h hD (L.A _ f1 _ f2 f3) (Nat.cast_sub ha) (hq a ((D - a : ℕ) : ℝ) hD (Nat.cast_sub ha))
    refine le_trans (le_of_eq ?_) this
    push_cast; ring
  have finB : ∀ p < n, ∀ {bl : ℕ}, 319488 * (lan PB (hlay H p) + lan Be (hlay H p) * (EC (hcell H p) - lan E (hlay H p))) ≤ bl * 23616552960 →
      319488 * (ily K E lam).B (EC (hcell H p)) ≤ bl := by
    intro p hp bl h
    obtain ⟨-, -, -, f1, -, -, f2, f3, -⟩ := F p hp
    have h : ((319488 * (lan PB (hlay H p) + lan Be (hlay H p) * (EC (hcell H p) - lan E (hlay H p))) : ℕ) : ℝ) ≤ ((bl * 23616552960 : ℕ) : ℝ) := by exact_mod_cast h
    rw [Nat.cast_mul, ← L.B _ f1 _ f2 f3] at h
    push_cast at h
    refine le_of_mul_le_mul_right (a := DL) ?_ (by norm_num)
    linarith
  refine ⟨hD, h2, ⟨fun i => ?_, fun i => ?_, fun i => ?_, Nat.le_of_ble_eq_true h3, dl_shl0 P, ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => (xpc_succ P p).symm, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩, fun p hp => ?_⟩
  · rcases Nat.lt_or_ge i (2 * n) with g | g
    · obtain ⟨p, hp, rfl | rfl⟩ := lanes i g
      · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, f, -⟩ := F p hp; exact f.trans_le (by norm_num)
      · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, f, -⟩ := F p hp; exact f.trans_le (by norm_num)
    · rw [dl_zero h5 g]; norm_num
  · rcases Nat.lt_or_ge i (2 * n) with g | g
    · obtain ⟨p, hp, rfl | rfl⟩ := lanes i g
      · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, f, -⟩ := F p hp; exact f.trans_le (by norm_num)
      · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, f⟩ := F p hp; exact f.trans_le (by norm_num)
    · rw [dl_zero h6 g]; norm_num
  · rcases Nat.lt_or_ge i (2 * n) with g | g
    · obtain ⟨p, hp, rfl | rfl⟩ := lanes i g
      · obtain ⟨f1, f2, -⟩ := F p hp; omega
      · exact (F p hp).2.1
    · rw [dl_zero h7 g]; exact Nat.zero_le _
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [xpc_succ, ← h4]; congr 1
  · obtain ⟨f, -, -, -, -, -, -, -, g, -⟩ := F p hp
    rw [xpc_succ, g]; exact f
  · obtain ⟨-, -, -, -, -, -, -, -, g, -⟩ := F p hp
    exact g.symm
  · obtain ⟨f1, f2, -, -, -, -, -, -, g, s, -⟩ := F p hp
    rw [g]; exact fin p hp (by omega) s
  · obtain ⟨-, f2, -, -, -, -, -, -, -, -, s, -⟩ := F p hp
    rw [xpc_succ]; exact fin p hp f2 s
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, s, -⟩ := F p hp
    exact finB p hp s
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, s, -⟩ := F p hp
    exact finB p hp s
  · obtain ⟨-, -, f1, -, f2, f3, -, -, g, -⟩ := F p hp
    rw [xpc_succ, g]; exact ⟨f1, f2, f3⟩

/-- all data of a certificate -/
structure Dat where
  /-- number of node intervals -/
  NI : ℕ
  /-- number of cells of the tables of `Kbar` and `Ebar` -/
  NC : ℕ
  /-- boundaries of the cells, unit `2^-16` -/
  XC : TabF
  /-- upper bounds of `10^7 (Kbar - budget) + 2^32` -/
  GC : TabF
  /-- lower bounds of `10^7 Ebar` -/
  EC : TabF
  /-- nodes, unit `2^-16` -/
  NF : TabF
  /-- numbers of pieces -/
  CF : TabF
  AF : TabF
  VF : TabF
  QF : TabF
  WF : TabF
  RF : TabF
  GF : ℕ → ℕ → ℕ
  TG : TabF
  SF : TabF
  BF : TabF
  PF : TabF
  HF : TabF
  KW : ℕ
  KR : ℕ
  SK : ℕ
  KC : ℕ
  LN : ℕ
  PG : ℕ
  PL : ℕ
  PD : ℕ
  GA : ℕ
  SG : List (List ℕ)
  LK : ℕ
  LE : ℕ
  LA : ℕ
  LB : ℕ
  LP : ℕ
  LQ : ℕ
  LW : ℕ

/-- the kernel facts about the tables -/
structure Dat.TabOK (D : Dat) : Prop where
  kap : kapok D.KW D.KR D.SK D.KC = true
  node : ∀ i ≤ D.NI, nodeok (D.AF i) (D.VF i) (D.QF i) D.KR D.SK (lan D.LN i) = true
  pair : ∀ i ≤ D.NI, ∀ j ≤ D.NI, j ≤ i + 1 → pairok (wd D.WF i j) (D.AF i) (D.VF j) (D.QF i) (D.QF j) (Nat.land (rw D.RF i j) m1680) (D.GF i j) D.PD D.PG D.PL D.SG = true
  mb : ∀ i < D.NI, ∀ j ≤ i, mbok (rw D.RF i j) (D.GF i j) (D.GF (i + 1) j) (D.GF i (j + 1)) (D.GF (i + 1) (j + 1)) = true
  row : ∀ t ≤ 512, ∃ p, trow (D.TG t) p = true
  cell : ∀ t < 512, ∃ p, cellok D.PD (cbF D.TG t) (cbF D.TG (t + 1)) p = true
  seg : segok D.TG D.GA = true
  lst : lchks D.TG D.GA D.SG 0 = true
  wt : wtok D.PG D.PL
  lay : layok D.LK D.LE D.LA D.LB D.LP D.LQ D.LW = true
  side : ∀ i < D.NI, sideok D.XC D.GC D.EC D.NC D.LK D.LE D.LA D.LB D.LP D.LQ (D.NF i) (D.NF (i + 1) - D.NF i) (D.SF i) (D.BF i) (D.PF i) (D.HF i)
    (lan (wd D.WF i i) 33) (lan (wd D.WF i (i + 1)) 33) (lan (wd D.WF (i + 1) (i + 1)) 33) (lan D.LN i) (lan D.LN (i + 1)) (D.CF i) = true
  n0 : D.NF 0 = 0
  n1 : 52 * 65536 < D.NF D.NI

/-- the kernel facts about the boxes over the node intervals `i, j` -/
def Dat.RowOK (D : Dat) (i j : ℕ) : Prop :=
  ∃ (AS k0 : ℕ) (l : List ℕ), row D.TG D.WF D.RF D.NF D.CF D.SF D.BF D.PF D.KC AS i j k0 l = true ∧
    ∀ t, bw AS t = 0 ∨ ∃ h, boxA D.TG D.WF D.RF D.NF D.SF D.BF D.PF D.KC i j (bw AS t) h = true

theorem m1680_eq : m1680 = 2 ^ 1680 - 1 := by change 1 <<< 1680 - 1 = _; rw [shl, one_mul]

/-- **The triangle check.** -/
theorem neg_of_check (D : Dat) (hT : D.TabOK) (hR : ∀ i < D.NI, ∀ j ≤ i, D.RowOK i j)
    (hK : ∀ c < D.NC, ∀ r : ℝ, 0 < r → r ≤ 52 → D.XC c ≤ 65536 * r → 65536 * r < D.XC (c + 1) → 10 ^ 7 * (Kbar r - budget) ≤ D.GC c - 2 ^ 32)
    (hE : ∀ c < D.NC, ∀ r : ℝ, 0 < r → r ≤ 52 → D.XC c ≤ 65536 * r → 65536 * r < D.XC (c + 1) → D.EC c ≤ 10 ^ 7 * Ebar r) : PartA3.Neg := by
  have K := kapok_sound hT.kap
  have N : ∀ i ≤ D.NI, NodeOK (D.AF i) (D.VF i) (D.QF i) D.KR D.SK (lan D.LN i) := fun i hi => nodeok_sound (hT.node i hi)
  have gr : Grid D.TG D.PD D.GA := ⟨hT.row, hT.cell, hT.seg⟩
  have P : ∀ i ≤ D.NI, ∀ j ≤ D.NI, j ≤ i + 1 → PairF' (wd D.WF i j) (Nat.land (rw D.RF i j) m1680) (D.GF i j) (Gram 144 (Lz D.AF) i j) := fun i hi j hj hij =>
    pairok_sound (LN := fun i => lan D.LN i) gr hT.lst hT.wt (hT.pair i hi j hj hij)
      (by unfold wd; rw [m4480_eq, land_mask, show (2:ℕ) ^ 4480 = XX ^ 35 from pow_mul 2 128 35]; exact Nat.mod_lt _ (by positivity))
      (by rw [m1680_eq, land_mask, show (2:ℕ) ^ 1680 = YY ^ 21 from pow_mul 2 80 21]; exact Nat.mod_lt _ (by positivity)) (N i hi) (N j hj)
  have L := layok_sound hT.lay
  have S : ∀ i < D.NI, _ := fun i hi => sideok_sound (q := dgq 144 (Lz D.AF) (kz D.KW) i) L (hT.side i hi) (fun a c hD hc => by
    have hD' : ((D.NF (i + 1) - D.NF i : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
    have l0 : ((∑ r ∈ range 144, kz D.KW r * Lz D.AF 0 i r : ℤ) : ℝ) = lan D.LN i - 2 ^ 30 := by
      have := lin_sound K (N i hi.le); rw [eq_sub_iff_add_eq]; exact_mod_cast this.symm
    have l1 : ((∑ r ∈ range 144, kz D.KW r * Lz D.AF 0 (i + 1) r : ℤ) : ℝ) = lan D.LN (i + 1) - 2 ^ 30 := by
      have := lin_sound K (N (i + 1) hi); rw [eq_sub_iff_add_eq]; exact_mod_cast this.symm
    unfold dgq
    rw [lan33 (P i hi.le i hi.le (by omega)).w, lan33 (P i hi.le (i + 1) hi le_rfl).w, lan33 (P (i + 1) hi (i + 1) hi (by omega)).w, l0, l1, hc]
    field_simp)
  have hnod : ∀ i < D.NI, D.NF i < D.NF (i + 1) := fun i hi => by have := (S i hi).1; omega
  have T : Tabs D.TG D.WF D.RF D.NF D.CF D.SF D.BF D.PF D.NI (Gram 144 (Lz D.AF))
      (sT D.NF D.CF 144 (Lz D.AF) (kz D.KW) (fun i => xpc (D.PF i)) (fun i p => (D.GC (hcell (D.HF i) p) : ℤ) - 2 ^ 32) (fun i p => D.EC (hcell (D.HF i) p)) (ily D.LK D.LE D.LW).A)
      (bT D.CF (fun i => xpc (D.PF i)) (fun i p => D.EC (hcell (D.HF i) p)) (ily D.LK D.LE D.LW).B) := by
    refine ⟨fun i hi => ⟨hnod i hi, (S i hi).2.2.1.hD⟩, fun i hi j hj hij => (P i hi j hj hij).w, fun i hi j hj hij => (P i hi j hj hij).R, fun i hi j hj => ?_, fun g hg => ?_, fun i hi => ?_, fun i hi => (S i hi).2.1⟩
    · exact mbok_sound (hT.mb i hi j hj) (P i hi.le j (by omega) (by omega)) (P (i + 1) hi j (by omega) (by omega)) (P i hi.le (j + 1) (by omega) (by omega)) (P (i + 1) hi (j + 1) (by omega) (by omega))
    · obtain ⟨p, hp⟩ := hT.row g hg; exact ⟨_, _, _, trow_sound hp⟩
    · exact (S i hi).2.2.1.side fun h0 h1 => dgq_convex _ _ _ _ h0 h1
  refine neg_of_rows T (fun i hi => ?_) (fun i hi j hj => ?_) hT.n0 hT.n1 K.kc L.mono L.cr (fun i hi p hp r r0 r1 h0 h1 => ?_)
  · have H := (S i hi).2.2.1
    exact ⟨H.x0, H.xn, H.xm, fun p hp => ⟨H.p0 p hp, H.p1 p hp⟩⟩
  · obtain ⟨AS, k0, l, h1, h2⟩ := hR i hi j hj
    exact row_sound T hi hj h1 h2
  · obtain ⟨c1, c2, c3⟩ := (S i hi).2.2.2 p hp
    have c2 : (D.XC (hcell (D.HF i) p) : ℝ) ≤ (D.NF i + xpc (D.PF i) p : ℕ) := by exact_mod_cast c2
    have c3 : ((D.NF i + xpc (D.PF i) (p + 1) : ℕ) : ℝ) ≤ D.XC (hcell (D.HF i) p + 1) := by exact_mod_cast c3
    refine ⟨?_, hE _ c1 r r0 r1 (c2.trans h0) (h1.trans_le c3)⟩
    refine (hK _ c1 r r0 r1 (c2.trans h0) (h1.trans_le c3)).trans (le_of_eq ?_)
    push_cast; ring
end SigmaFourteen.PartB
