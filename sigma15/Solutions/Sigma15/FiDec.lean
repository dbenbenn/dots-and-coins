import Solutions.Sigma15.SxG0
import Solutions.Sigma15.FiTabV
import Solutions.Sigma15.NumTabV
import Solutions.Sigma15.StoR
/-!
# Bins from bytes

The format of `native/gen/genbins.py`: signed words of 64 bits. Nothing is assumed of the data: `chkG` checks the bins that were read.
-/
set_option autoImplicit false
namespace SigmaFifteen.Num
/-- the word `k` -/
def wd (b : ByteArray) (k : ℕ) : ℤ := let x := (List.range 8).foldr (fun i a => a * 256 + (b.get! (8 * k + i)).toNat) 0; if x < 9223372036854775808 then x else (x : ℤ) - 18446744073709551616
def wn (b : ByteArray) (k : ℕ) : ℕ := (wd b k).toNat
/-- the packed polynomial with the coefficients `s` times the words from `p` on -/
def pkW (b : ByteArray) (p : ℕ) (s : ℤ) : ℕ :=
  ((s * wd b p + (s * wd b (p + 1)) * 2 ^ 1120 + (s * wd b (p + 2)) * 2 ^ 1280 + (s * wd b (p + 3)) * 2 ^ 2240 + (s * wd b (p + 4)) * 2 ^ 2400 + (s * wd b (p + 5)) * 2 ^ 2560) % (2 ^ 3360 : ℤ)).toNat
def boxW (b : ByteArray) (p : ℕ) : Box := ⟨pkW b p 1, pkW b (p + 6) 1, pkW b p (-1), pkW b (p + 6) (-1), wn b (p + 18), wn b (p + 19), wn b (p + 21), pkW b (p + 12) 1, wn b (p + 20), wn b (p + 22)⟩
/-- `n` pieces from the word `p` on, and the next word -/
def pcsW (b : ByteArray) : ℕ → ℕ → List Pc → List Pc × ℕ
  | 0, p, A => (A.reverse, p)
  | n + 1, p, A => let h := p + 54; let m := wn b (h + 7)
    pcsW b n (h + 8 + m) (⟨wn b p, wn b (p + 1), wn b (p + 2), wn b (p + 3), wn b (p + 4), boxW b (p + 8), boxW b (p + 31), wn b (p + 5), wn b (p + 6),
      ⟨wn b h, wn b (h + 1), wn b (h + 2), wn b (h + 3), wn b (h + 4), wn b (h + 5), wn b (h + 6), (List.range m).map fun i => wd b (h + 8 + i)⟩, wn b (p + 7)⟩ :: A)
def binsW (b : ByteArray) : ℕ → ℕ → List BinC → List BinC
  | 0, _, A => A.reverse
  | f + 1, p, A => if b.size < 8 * (p + 7) then A.reverse else let P := pcsW b (wn b (p + 6)) (p + 7) []
    binsW b f P.2 (⟨wn b p, wn b (p + 1), P.1, wn b (p + 2), wn b (p + 3), wn b (p + 4), wn b (p + 5)⟩ :: A)
/-- bins of a file of `len` bytes, stored as a number -/
def binsN (x len : ℕ) : List BinC := binsW (Sto.bytesA 64 x len ByteArray.empty) len 0 []
/-- the grid with `nu` directions and `ns` steps of a band; areas of the bins that are not in the list: `0` and the bound of `gapU` -/
def gridW (nu ns : ℕ) (B : List BinC) : GridD :=
  let A := B.foldl (fun (A : Array (Option (ℕ × ℕ))) b => A.setIfInBounds (b.l * nu + b.j) (some (b.V0, b.V1))) (Array.replicate (12 * ns * nu) none)
  ⟨12, ns, 36 * ns, nu, 256 / nu, (List.range (12 * ns * nu)).map fun i => match A[i]! with
    | some v => v
    | none => (0, gapU tabV (256 / nu * (i % nu)) (256 / nu * (i % nu + 1)) (36 * ns + i / nu) (36 * ns))⟩
def allP {α : Type} (f : α → Bool) (L : List α) : Bool := (L.map fun x => Task.spawn fun _ => f x).all Task.get
theorem allP_eq {α : Type} (f : α → Bool) (L : List α) : allP f L = L.all f := by unfold allP; rw [List.all_map]; rfl
/-- `volChk`, row by row with arrays -/
def volP (g : GridD) (B : List BinC) : Bool :=
  let V := g.V.toArray; let A := B.foldl (fun (A : Array ℕ) b => A.setIfInBounds (b.l * g.A + b.j) (b.V0 + 1)) (Array.replicate (g.L * g.ns * g.A) 0)
  Nat.blt 0 g.L && Nat.blt 0 g.ns && Nat.blt 0 g.ld && Nat.blt 0 g.A && Nat.beq (g.A * g.w) 256 &&
  B.all (fun b => V[b.l * g.A + b.j]?.getD (0, 0) == (b.V0, b.V1)) &&
  allP (fun l => let R := (B.filter fun b => Nat.beq b.l l).map BinC.j
    (List.range g.A).all fun j => R.any (Nat.beq j) || (Nat.beq (V[l * g.A + j]?.getD (0, 0)).1 0 && Nat.ble (gapU tabV (g.w * j) (g.w * (j + 1)) (g.ld + l) g.ld) (V[l * g.A + j]?.getD (0, 0)).2)) (List.range (g.L * g.ns))
theorem volP_ok {g : GridD} {B : List BinC} (h : volP g B = true) : volChk tabV g (B.map fun b => (b.l, b.j, b.V0, b.V1)) := by
  unfold volP at h
  extract_lets V A at h
  have e : ∀ k, V[k]?.getD (0, 0) = g.V.getD k (0, 0) := fun k => by simp [V, List.getD_eq_getElem?_getD]
  simp only [allP_eq, e, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, List.all_eq_true, beq_iff_eq, Bool.or_eq_true, List.any_eq_true, List.mem_map, List.mem_filter, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  refine ⟨h1, h2, h3, h4, h5, fun l hl j hj => ?_⟩
  rcases h7 l hl j hj with ⟨x, ⟨b, ⟨hb, rfl⟩, rfl⟩, rfl⟩ | h
  · left
    have := h6 b hb
    simp only [GridD.V0, GridD.V1, this]
    exact List.mem_map_of_mem hb
  · exact Or.inr h
/-- **the check of a file of bins** -/
def chkG (g : GridD) (B : List BinC) : Bool := allP (fun b => b.chkF NumF.tabV g) B && volP g B
theorem chkG_ok {g : GridD} {B : List BinC} (h : chkG g B = true) : (∀ b ∈ B, b.Good g) ∧ g.VolOK := by
  rw [chkG, allP_eq, Bool.and_eq_true, List.all_eq_true] at h
  have k := fun b hb => BinC.goodF NumF.tabV_ok (h.1 b hb)
  exact ⟨fun b hb => (k b hb).1, volG_ok tabV_ok B (fun b hb => (k b hb).2) (volP_ok h.2)⟩
end SigmaFifteen.Num
#print axioms SigmaFifteen.Num.chkG_ok
