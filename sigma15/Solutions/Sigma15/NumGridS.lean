import Solutions.Sigma15.NumRevS
import Solutions.Sigma15.NumBinS
import Solutions.Sigma15.NumFinS
/-!
# The integer checker: the grid of bins, the coefficients of the rule, the files (`CHECKER.md`, 6)
What depends only on the rule and the bins is checked once (`GridD.VolOK`, `SetOK`), every cell of distances once (`CellS` in `NumGrid`), a file of pairs of cells only has products (`pairG`).
-/
set_option autoImplicit false
namespace SigmaFifteen.Num

/-- the grid of bins: `L` bands of the rule from `1` on, each of width `ns / ld` and cut into `ns` parts, `A` directions of `w` table angles;
`V`: areas from below and from above, unit `1 / (√3 2 ^ 40)`, bin `(l, j)` at the index `l A + j` -/
structure GridD where
  (L ns ld A w : ℕ)
  V : List (ℕ × ℕ)
def GridD.V0 (g : GridD) (i : ℕ × ℕ) : ℕ := (g.V.getD (i.1 * g.A + i.2) (0, 0)).1
def GridD.V1 (g : GridD) (i : ℕ × ℕ) : ℕ := (g.V.getD (i.1 * g.A + i.2) (0, 0)).2
def GridD.I (g : GridD) : Finset (ℕ × ℕ) := Finset.range (g.L * g.ns) ×ˢ Finset.range g.A
/-- a bin with its pieces -/
structure BinG where
  (l j m m' : ℕ)
  P : List Piece
  (ew V0 V1 : ℕ)
def BinG.chk (tab : ℕ) (g : GridD) (b : BinG) : Bool :=
  binGeo tab (g.w * b.j) (g.w * (b.j + 1)) (g.ld + b.l) (g.ld + b.l + 1) g.ld b.m b.m' b.P b.ew b.V0 b.V1
/-- every bin is in the list `B`, given as `(l, j, V0, V1)`, or its area is only bounded from above -/
def volChk (tab : ℕ) (g : GridD) (B : List (ℕ × ℕ × ℕ × ℕ)) : Prop :=
  0 < g.L ∧ 0 < g.ns ∧ 0 < g.ld ∧ 0 < g.A ∧ g.A * g.w = 256 ∧
    ∀ l ∈ List.range (g.L * g.ns), ∀ j ∈ List.range g.A, (l, j, g.V0 (l, j), g.V1 (l, j)) ∈ B ∨ (g.V0 (l, j) = 0 ∧ gapU tab (g.w * j) (g.w * (j + 1)) (g.ld + l) g.ld ≤ g.V1 (l, j))
instance (tab : ℕ) (g : GridD) (B : List (ℕ × ℕ × ℕ × ℕ)) : Decidable (volChk tab g B) := by unfold volChk; infer_instance

/-- the coefficient of a product in units of `ku` for the number `k` of the rule and an area in `[v0, v1]` -/
def coefOK (k : ℤ) (v0 v1 ku : ℕ) (c : Coef) : Prop :=
  (c.neg = false ∧ k ≤ 0 ∧ (-k).toNat * v1 ≤ c.up * ku) ∨ (c.neg = true ∧ 0 ≤ k ∧ c.dn * ku ≤ k.toNat * v0 ∧ k.toNat * v1 ≤ c.up * ku)
instance (k : ℤ) (v0 v1 ku : ℕ) (c : Coef) : Decidable (coefOK k v0 v1 ku c) := by unfold coefOK; infer_instance
/-- a product: bin, kinds of both partners; coefficient; places of the strings of both cells -/
abbrev PairE := ((ℕ × ℕ) × Fin 2 × Fin 2) × Coef × ℕ × ℕ
/-- a string: bin and kind (`0`: `D`, `1`: `N`) -/
abbrev Key := (ℕ × ℕ) × Fin 2
/-- **The coefficients of the pair term**: `Kn` the rule, `kx`, `ky` the strings of the two cells, `Cs` the products, `o'` pays for the products that are not listed. -/
def SetOK (g : GridD) (Kn : ℕ → Fin 2 → Fin 2 → ℤ) (n ku o' : ℕ) (kx ky : List Key) (Cs : List PairE) : Prop :=
  0 < ku ∧ (Cs.map Prod.fst).Nodup ∧ (Cs.map fun x => x.2.1.up).sum ≤ 65536 ∧
  (∀ x ∈ Cs, x.1.1 ∈ g.I ∧ 1 ≤ g.V0 x.1.1 ∧ kx[x.2.2.1]? = some (x.1.1, x.1.2.1) ∧ ky[x.2.2.2]? = some (x.1.1, x.1.2.2) ∧
    coefOK (Kn (x.1.1.1 / g.ns) x.1.2.1 x.1.2.2) (g.V0 x.1.1) (g.V1 x.1.1) ku x.2.1) ∧
  30064771072 * n * (∑ i ∈ g.I, ∑ a, ∑ a', if (i, a, a') ∈ Cs.map Prod.fst then 0 else (-Kn (i.1 / g.ns) a a').toNat * g.V1 i) ≤ 2 * ku * o'
instance (g : GridD) (Kn : ℕ → Fin 2 → Fin 2 → ℤ) (n ku o' : ℕ) (kx ky : List Key) (Cs : List PairE) : Decidable (SetOK g Kn n ku o' kx ky Cs) := by
  unfold SetOK; infer_instance
/-- **The coefficients of the term of one partner** -/
def SetOK1 (g : GridD) (Kn : ℕ → Fin 2 → ℤ) (n ku o' : ℕ) (kx : List Key) (Cs : List (Key × Coef × ℕ)) : Prop :=
  0 < ku ∧ (Cs.map Prod.fst).Nodup ∧
  (∀ x ∈ Cs, x.1.1 ∈ g.I ∧ 1 ≤ g.V0 x.1.1 ∧ kx[x.2.2]? = some x.1 ∧ coefOK (Kn (x.1.1.1 / g.ns) x.1.2) (g.V0 x.1.1) (g.V1 x.1.1) ku x.2.1) ∧
  4096 * n * (∑ i ∈ g.I, ∑ a, if (i, a) ∈ Cs.map Prod.fst then 0 else (-Kn (i.1 / g.ns) a).toNat * g.V1 i) ≤ ku * o'
instance (g : GridD) (Kn : ℕ → Fin 2 → ℤ) (n ku o' : ℕ) (kx : List Key) (Cs : List (Key × Coef × ℕ)) : Decidable (SetOK1 g Kn n ku o' kx Cs) := by
  unfold SetOK1; infer_instance

/-- **One bin on one cell of distances**: `LN` stores the strings of `N`; `hs` the hints of the pieces -/
def cellKN (tab : ℕ) (n : ℕ) (C : Cell) (AN : ℕ) (b : BinG) (hs : List RegH) (LN : ℕ) : Bool :=
  (fun F => cellN tab C F AN (b.ew *' F.T /' 1073741824 +' 1) ((b.P.zip hs).map fun x => (x.1.b, x.1.w, x.2)) LN) (mkFmt n 128) && Nat.beq hs.length b.P.length &&
    S4.small (mkFmtS n 64) (S4.load (mkFmtS n 64) LN)
/-- the same with `LD`, the strings of `D`; `hm` the hints of the directions of the pieces -/
def cellKD (tab : ℕ) (n : ℕ) (C : Cell) (AN : ℕ) (b : BinG) (hs hm : List RegH) (LN LD : ℕ) : Bool :=
  (fun F => cellDN tab C F AN (b.ew *' F.T /' 1073741824 +' 1) ((b.P.zip hs).map fun x => (x.1.b, x.1.w, x.2)) ((b.P.zip hm).map fun x => (x.1.bM, x.1.w, x.2)) LN LD) (mkFmt n 128) &&
    Nat.beq hs.length b.P.length && Nat.beq hm.length b.P.length && S4.small (mkFmtS n 64) (S4.load (mkFmtS n 64) LN) && S4.small (mkFmtS n 64) (S4.load (mkFmtS n 64) LD)
def cellRC (rc rho : ℕ) : Bool := Nat.ble 1 rho && Nat.ble rho 134217728 && Nat.ble (rho +' 1) rc && Nat.ble (rc +' rho) 16106127360
def fmtRC (n : ℕ) : Bool := Nat.ble 64 n && Nat.ble n 1536 && Nat.beq (TU %' n) 0

/-- string number `i` of a cell -/
def nth : List ℕ → ℕ → ℕ
  | [], _ => 0
  | a :: L, i => cond (Nat.beq i 0) a (nth L (i -' 1))
/-- the sums of all products, with the strings taken from the lists of the two cells -/
def prodsG (F : Fmt) (k : ℕ) (SX SY : List ℕ) : List (Coef × ℕ × ℕ) → Prods → Prods
  | [], t => t
  | (c, a, b) :: L, t => prodsG F k SX SY L (t.add1 c ((deriveS F (S4.load F (nth SX a))).revB F k) (deriveS F (S4.load F (nth SY b))))
/-- all lanes of a table are below `2 ^ 62` -/
def tabBd (F : Fmt) (t : ℕ) : Bool := Nat.blt t (1 <<' (64 *' F.n)) && Nat.beq ((t >>' 62) &' (3 *' F.J)) 0
/-- **The check of a pair of cells**: strings `SX`, `SY`, products `Cs`, tables at the four corners -/
def pairG (F : Fmt) (k : ℕ) (Cs : List (Coef × ℕ × ℕ)) (o : ℕ) (SX SY : List ℕ) (t00 t01 t10 t11 : ℕ) : Bool :=
  tabBd F t00 && tabBd F t01 && tabBd F t10 && tabBd F t11 && tabOK F ((prodsG F k SX SY Cs Prods.zero).both F k) o t00 t01 t10 t11
/-- one partner -/
def oneG (F : Fmt) (Cs : List (Coef × ℕ)) (o : ℕ) (SX : List ℕ) (s0 s1 : ℕ) : Bool :=
  oneOK F (Cs.map fun x => (x.1, S4.load F (nth SX x.2))) o s0 s1
end SigmaFifteen.Num
