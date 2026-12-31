import Solutions.Sigma15.StoH
import Solutions.Sigma15.Ex.QRule
import Solutions.Sigma15.FiDec
/-! # Grids of any size for the files of pairs: areas from arrays, the rule for every grid with 12 labels -/
set_option autoImplicit false
namespace SigmaFifteen.Num
/-- the areas as an array -/
def GridD.arr (g : GridD) : Array (ℕ × ℕ) := g.V.toArray
def arV0 (V : Array (ℕ × ℕ)) (A : ℕ) (i : ℕ × ℕ) : ℕ := (V[i.1 * A + i.2]?.getD (0, 0)).1
def arV1 (V : Array (ℕ × ℕ)) (A : ℕ) (i : ℕ × ℕ) : ℕ := (V[i.1 * A + i.2]?.getD (0, 0)).2
theorem arV0_eq (g : GridD) : arV0 g.arr g.A = g.V0 := by funext i; simp [arV0, GridD.V0, GridD.arr, List.getD_eq_getElem?_getD]
theorem arV1_eq (g : GridD) : arV1 g.arr g.A = g.V1 := by funext i; simp [arV1, GridD.V1, GridD.arr, List.getD_eq_getElem?_getD]
end SigmaFifteen.Num
namespace SigmaFifteen.Pr
open Num
/-- the keys are bins of the grid with a positive area -/
def keysOK (V : Array (ℕ × ℕ)) (A n1 : ℕ) (ks : List Key) : Bool := ks.all fun k => Nat.blt k.1.1 n1 && Nat.blt k.1.2 A && Nat.ble 1 (arV0 V A k.1)
theorem keysOK_ok {g : GridD} {ks : List Key} (h : keysOK g.arr g.A (g.L * g.ns) ks = true) : ∀ k ∈ ks, k.1 ∈ g.I ∧ 1 ≤ g.V0 k.1 := fun k hk => by
  simp only [keysOK, List.all_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, arV0_eq] at h
  exact ⟨GridD.mem_I.2 (h k hk).1, (h k hk).2⟩
theorem ruleL {g : GridD} (hg : g.L = 12) : RuleIs g One.q15 FS.Kn 1048576 := by
  have := ruleF
  unfold RuleIs at this ⊢
  rw [hg]; exact this
end SigmaFifteen.Pr
namespace SigmaFifteen.Sto
open Num Pr Sx
/-- the areas `wid` are right for the bands `1 + l / 36` -/
theorem wid_ok : ∀ l < 12, Wid One.b15 l ((wid[l]?.getD 0 : ℕ) / 1000000) := by
  intro l hl
  interval_cases l
  · exact ⟨0.0, 0.16905, 0.99999, 1.01419, by norm_num [One.b15, wid]⟩
  · exact ⟨0.16666, 0.2374, 1.01379, 1.0278, by norm_num [One.b15, wid]⟩
  · exact ⟨0.2357, 0.29006, 1.0274, 1.04122, by norm_num [One.b15, wid]⟩
  · exact ⟨0.28867, 0.33454, 1.04083, 1.05448, by norm_num [One.b15, wid]⟩
  · exact ⟨0.33333, 0.37375, 1.05409, 1.06757, by norm_num [One.b15, wid]⟩
  · exact ⟨0.37267, 0.40923, 1.06718, 1.0805, by norm_num [One.b15, wid]⟩
  · exact ⟨0.40824, 0.44187, 1.08012, 1.09328, by norm_num [One.b15, wid]⟩
  · exact ⟨0.44095, 0.47226, 1.0929, 1.10591, by norm_num [One.b15, wid]⟩
  · exact ⟨0.4714, 0.5008, 1.10554, 1.1184, by norm_num [One.b15, wid]⟩
  · exact ⟨0.5, 0.52781, 1.11803, 1.13075, by norm_num [One.b15, wid]⟩
  · exact ⟨0.52704, 0.5535, 1.13038, 1.14297, by norm_num [One.b15, wid]⟩
  · exact ⟨0.55277, 0.57805, 1.1426, 1.15506, by norm_num [One.b15, wid]⟩
/-- `file_ok` with the setup of `native/store/mkpair.py`: all numbers of the grid from the array `V` -/
theorem file_set {g : GridD} (hg : g.VolOK) (gL : g.L = 12) (gd : g.bd = One.b15) {V : Array (ℕ × ℕ)} (eV : V = g.arr) {Bs : List BinC} (hB : ∀ b ∈ Bs, b.Good g) {der : BinC → Bool} {L : List (BinC × Bool)} (eL : L = Bs.map fun b => (b, der b))
    {B : List (Bb × Bool)} (eB : B = toB L) {ks : List Key} (ek : ks = keysB B) (hk : keysOK V g.A (g.L * g.ns) ks = true) {Z : Setup} (hZ : Z.ok (g.L * g.ns) g.A g.ns (arV0 V g.A) (arV1 V g.A) FS.Kn = true)
    {E : Env} (e1 : E.n1 = g.L * g.ns) (e2 : E.n2 = g.A) (e3 : E.ns = g.ns) (e4 : E.V1 = arV1 V g.A) (e5 : E.Kn = FS.Kn) (e6 : E.tab = tabV) (e7 : E.B = B) (e8 : E.B' = B) {o : ℕ}
    {Q : Tab} {XS YS : List Side} {J C : List (ℕ × ℕ)} {S : List ℕ} {co : Bool} (h : fileB Q Z E o 1048576 XS YS J C S co = true) :
    (∀ c ∈ C, Cell 12 One.b15 One.q15 Q c.1 c.2) ∧ (∀ c ∈ S, Strip 12 One.b15 One.q15 Q c) ∧ (co = true → Part 12 One.b15 One.q15 Q 0 0 0 0 true true) := by
  subst eV eL eB ek
  rw [arV0_eq, arV1_eq] at hZ
  have hb : ∀ b ∈ Bs.map (fun b => (b, der b)), b.1.Good g := fun b hb => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
    exact hB a ha
  have hV := keysOK_ok hk
  have := file_ok hg (gd ▸ One.b15_start) (gd ▸ One.b15_mono) (gd ▸ gL ▸ wid_ok) (ruleL gL) hZ (E := E) ⟨e1, e2, e3, fun i => by rw [e4, arV1_eq], e5⟩ (e6 ▸ tabV_ok) hb hb e7 e8 (e7 ▸ hV) (e8 ▸ hV) h
  rwa [gd, gL] at this
end SigmaFifteen.Sto
#print axioms SigmaFifteen.Num.arV1_eq
#print axioms SigmaFifteen.Pr.ruleL
#print axioms SigmaFifteen.Sto.file_set
