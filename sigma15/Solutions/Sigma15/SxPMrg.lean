import Solutions.Sigma15.SxPHalf
/-!
# Strings with halved pieces; a cell of distances from its parts

The strings of the parts are merged into one string: the outer nodes with a shift, partial sums of the deviations in `dl`; the merged string is a hint, checked by `mrgOK`.
-/
set_option autoImplicit false
namespace SigmaFifteen.Sx
open Pr (tab gi Fs)

/-- `digs` for weights with the factor `M` -/
def digsM (n T M : Nat) (sg : Bool) (X p q : Array Nat) (e : Nat) : Array Nat :=
  tab n fun i => let j := (i + (n - 1)) % n
    let a := X[12 * i + e]! + X[12 * j + 4 + e]! + X[12 * i + 6 + e]! + T * (p[i]! + X[12 * n]!)
    let b := X[12 * i + 2 + e]! + X[12 * j + 6 + e]! + X[12 * i + 4 + e]! + T * (q[i]! + X[12 * n + 1]!)
    if sg = true then a + 131072 * T * M - b else b + 131072 * T * M - a
theorem dif_eq (a b T P Q K : Nat) : a + T * P + K - (b + T * Q) = if Q ≤ P then a + T * (P - Q) + K - b else a + K - (b + T * (Q - P)) := by
  split
  · next h => obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h; rw [Nat.add_sub_cancel_left, Nat.mul_add]; omega
  · next h => obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_le h); rw [Nat.add_sub_cancel_left, Nat.mul_add]; omega
@[inline] def dif (a b T P Q K : Nat) : Nat := if Q ≤ P then a + T * (P - Q) + K - b else a + K - (b + T * (Q - P))
/-- `digsM`: the difference of the runs first, so the numbers stay small -/
def digsMF (n T M : Nat) (sg : Bool) (X p q : Array Nat) (e : Nat) : Array Nat :=
  let K := 131072 * T * M; let c := X[12 * n]!; let d := X[12 * n + 1]!
  tab n fun i => let j := if i = 0 then n - 1 else i - 1; let i' := 12 * i + e; let j' := 12 * j + e
    let a := X[i']! + X[j' + 4]! + X[i' + 6]!; let b := X[i' + 2]! + X[j' + 6]! + X[i' + 4]!; let P := p[i]! + c; let Q := q[i]! + d
    if sg = true then dif a b T P Q K else dif b a T Q P K
theorem tabGo_congr' {α : Type} {f g : Nat → α} : ∀ (k i : Nat) (a : Array α), (∀ j, i ≤ j → j < i + k → f j = g j) → Pr.tabGo f k i a = Pr.tabGo g k i a
  | 0, _, _, _ => rfl
  | k + 1, i, a, h => by
    unfold Pr.tabGo
    rw [h i (Nat.le_refl i) (by omega)]
    exact tabGo_congr' k (i + 1) _ fun j h1 h2 => h j (by omega) (by omega)
@[csimp] theorem digsM_eqF : @digsM = @digsMF := by
  funext n T M sg X p q e
  refine tabGo_congr' n 0 _ fun i _ h => ?_
  have e1 : (i + (n - 1)) % n = if i = 0 then n - 1 else i - 1 := by
    split
    · next h0 => subst h0; rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
    · next h0 => rw [show i + (n - 1) = i - 1 + n by omega, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
  dsimp only
  rw [e1]
  generalize (if i = 0 then n - 1 else i - 1) = j
  simp only [show ∀ x k : Nat, 12 * x + k + e = 12 * x + e + k from fun x k => by omega]
  unfold dif
  rw [← dif_eq, ← dif_eq]
/-- `fin` for weights with the factor `M` -/
def finM (n T M : Nat) (sg : Bool) (ew et : Nat) (X : Array Nat) : Fs × Bool :=
  let S := 16 * T * M
  let p := suf n X 10; let q := suf n X 11
  let y0 := digsM n T M sg X p q 0; let y1 := digsM n T M sg X p q 1
  let q0 := tab n fun i => (y0[i]! + 8 * T * M) / S; let q1 := tab n fun i => (y1[i]! + 8 * T * M) / S
  let dl := tab n fun i => cdN X[12 * i + 8]! S
  let sc := S / 262144 + 1
  let rs := tab n fun i =>
    let r := X[12 * i + 9]! + max (dst y0[i]! (S * q0[i]!)) (dst y1[i]! (S * q1[i]!))
    let u := dl[i]! + dl[(i + (n - 1)) % n]! + cdN r S
    let h := min (max q0[i]! q1[i]! + u - 8192) (12288 + u - min q0[i]! q1[i]!)
    let x := min (ew * 4096) (et * h)
    if x = 0 then cdN r S else cdN (r + (x / 4096 + 1) * sc) S
  (⟨tab n fun i => ((q0[i]! : Nat) : Int) - 8192, tab n fun i => ((q1[i]! : Nat) : Int) - 8192, tab n fun i => ((dl[i]! : Nat) : Int), tab n fun i => ((rs[i]! : Nat) : Int)⟩,
    (List.range n).all fun i => decide (0 < y0[i]!) && decide (0 < y1[i]!))
theorem range_all (f : Nat → Bool) (n : Nat) : (List.range n).all f = Pr.allLt n f := by
  have h : ∀ (k i : Nat), (List.range' i k).all f = Pr.allGo f k i := fun k => by
    induction k with
    | zero => intro i; rfl
    | succ k ih => intro i; rw [List.range'_succ, List.all_cons, ih]; rfl
  rw [List.range_eq_range']; exact h n 0
/-- `finM` without the list of the tiles -/
def finMF (n T M : Nat) (sg : Bool) (ew et : Nat) (X : Array Nat) : Fs × Bool :=
  let S := 16 * T * M; let H := 8 * T * M
  let p := suf n X 10; let q := suf n X 11
  let y0 := digsM n T M sg X p q 0; let y1 := digsM n T M sg X p q 1
  let q0 := tab n fun i => (y0[i]! + H) / S; let q1 := tab n fun i => (y1[i]! + H) / S
  let dl := tab n fun i => cdN X[12 * i + 8]! S
  let sc := S / 262144 + 1; let w := ew * 4096
  let rs := tab n fun i =>
    let r := X[12 * i + 9]! + max (dst y0[i]! (S * q0[i]!)) (dst y1[i]! (S * q1[i]!))
    let u := dl[i]! + dl[(i + (n - 1)) % n]! + cdN r S
    let h := min (max q0[i]! q1[i]! + u - 8192) (12288 + u - min q0[i]! q1[i]!)
    let x := min w (et * h)
    if x = 0 then cdN r S else cdN (r + (x / 4096 + 1) * sc) S
  (⟨tab n fun i => ((q0[i]! : Nat) : Int) - 8192, tab n fun i => ((q1[i]! : Nat) : Int) - 8192, tab n fun i => ((dl[i]! : Nat) : Int), tab n fun i => ((rs[i]! : Nat) : Int)⟩,
    Pr.allLt n fun i => decide (0 < y0[i]!) && decide (0 < y1[i]!))
@[csimp] theorem finM_eqF : @finM = @finMF := by
  funext n T M sg ew et X
  unfold finM finMF
  dsimp only
  rw [range_all]
def regPA (o : Opt) (K : Ctx) (M sg : Bool) (P : Pb) (A : Array Nat) : Array Nat × Bool :=
  onB (Bx.of (if M then P.bM else P.b)) A fun B => regA (o.tol.toFloat / 1000) K (65536 * 2 ^ o.dm) sg o.dm (P.w * 2 ^ o.dm) B #[] A
/-- `strB` with halving -/
def strBA (o : Opt) (K : Ctx) (b : Bb) (d : Bool) : Option (List Fs) :=
  binG (addG (regPA o K false true) b.P) (addG (regPA o K true false) b.P) (finM K.n K.T (2 ^ o.dm) true b.ew b.et) (finM K.n K.T (2 ^ o.dm) false b.ew b.et) d (Array.replicate (12 * K.n + 2) 0)
def strBsA (o : Opt) (K : Ctx) : List (Bb × Bool) → Option (List Fs)
  | [] => some []
  | b :: L => match strBA o K b.1 b.2 with
    | none => none
    | some X => match strBsA o K L with
      | none => none
      | some Y => some (X ++ Y)
/-- `strC` with halving -/
def strCA (o : Opt) (tab : Nat) (tb : Tb) (n : Nat) (C : Num.Cell) (L : List (Bb × Bool)) : Option (Array Fs) :=
  if 64 ≤ n ∧ n ≤ 16384 ∧ TU / n * n = TU then match Cd.of C with
    | some cd => (strBsA o ⟨tab, tb, C, cd, n, TU / n⟩ L).map List.toArray
    | none => none
  else none

/-! ### Parts of a cell -/
def f0 : Fs := ⟨#[], #[], #[], #[]⟩
/-- the first `i` with `f i` (or the last) -/
@[specialize] def fnd (f : Nat → Bool) : Nat → Nat → Nat
  | 0, i => i - 1
  | k + 1, i => if f i then i else fnd f k (i + 1)
/-- the merged string (a hint) with its partial sums: `u`, `v` at the lower, upper node of the part `j` in the tile `i` at `j n + i`, units `1 / (4096 k)` -/
def mrgH (n : Nat) (F : Array Fs) : Fs × Array Int × Array Int := Id.run do
  let k := F.size; let K : Int := k
  let A := (F.getD 0 f0).m0; let B := (F.getD (k - 1) f0).m1
  -- a tile is clean if all nodes agree and nothing is uncertain there: the sums start again after two clean tiles
  let cl := tab n fun i => F.all fun f => gi f.dl i == 0 && gi f.rs i == 0 && gi f.m0 i == gi A i && gi f.m1 i == gi A i
  let st := fnd (fun i => cl.getD i false && cl.getD ((i + 1) % n) false) n 0
  let mut u : Array Int := Array.replicate (k * n) 0
  let mut v : Array Int := Array.replicate (k * n) 0
  let mut ex : Array Int := Array.replicate n 0
  let mut dl : Array Int := Array.replicate n 0
  let mut sh : Array Int := Array.replicate n 0
  let mut S : Array Int := Array.replicate (2 * k) 0
  for i0 in [0:n] do
    let i := (st + 1 + i0) % n
    let mut lo : Int := 0; let mut hi : Int := 0
    for j in [0:k] do
      let f := F.getD j f0
      let x := S.getD (2 * j) 0 + K * gi f.m0 i - ((K - j) * gi A i + j * gi B i); let y := S.getD (2 * j + 1) 0 + K * gi f.m1 i - ((K - j - 1) * gi A i + (j + 1) * gi B i)
      S := (S.set! (2 * j) x).set! (2 * j + 1) y
      let e := K * gi f.dl i
      lo := min lo (min x y - e); hi := max hi (max x y + e)
    if cl.getD i false && cl.getD ((i + 1) % n) false || i0 + 1 == n then
      let tot := S.foldl (fun m x => max m x.natAbs) 0
      ex := ex.set! i (((tot + k - 1) / k : Nat) : Int); S := Array.replicate (2 * k) 0
      dl := dl.set! i (F.foldl (fun m f => max m (gi f.dl i)) 0)
    else
      let c := (lo + hi) / (2 * K)
      sh := sh.set! i c; dl := dl.set! i ((max (hi - K * c) (K * c - lo) + K - 1) / K)
      for j in [0:k] do
        u := u.set! (j * n + i) (S.getD (2 * j) 0 - K * c); v := v.set! (j * n + i) (S.getD (2 * j + 1) 0 - K * c)
  let rs := tab n fun i => F.foldl (fun m f => max m (gi f.rs i)) 0 + gi ex i
  let p := fun (m : Array Int) => tab n fun i => gi m i + gi sh i - gi sh ((i + (n - 1)) % n)
  return (⟨p A, p B, dl, rs⟩, u, v)
/-- one tile of one part: `a`, `b` the nodes `j`, `j + 1` of the merged string, `u'`, `v'` the sums before the tile -/
@[inline] def mrg1 (K a b u v u' v' : Int) (m0 m1 dl rs DL RS : Int) : Bool :=
  decide (K * dl + max u.natAbs v.natAbs ≤ K * DL) && decide (K * rs + max (K * m0 - a - (u - u')).natAbs (K * m1 - b - (v - v')).natAbs ≤ K * RS)
/-- the merged string `G` is right for the parts `F` -/
def mrgOK (n : Nat) (F : Array Fs) (G : Fs) (u v : Array Int) : Bool :=
  let K : Int := F.size
  (List.range F.size).all fun j => let f := F.getD j f0; Pr.allLt n fun i => let i' := (i + (n - 1)) % n
    mrg1 K ((K - j) * gi G.m0 i + j * gi G.m1 i) ((K - j - 1) * gi G.m0 i + (j + 1) * gi G.m1 i) (gi u (j * n + i)) (gi v (j * n + i)) (gi u (j * n + i')) (gi v (j * n + i'))
      (gi f.m0 i) (gi f.m1 i) (gi f.dl i) (gi f.rs i) (gi G.dl i) (gi G.rs i)
def mrg (n : Nat) (F : Array Fs) : Option Fs :=
  match mrgH n F with
  | (G, u, v) => if mrgOK n F G u v = true then some G else none
/-- all strings of the parts, one after the other -/
def parts (o : Opt) (tab : Nat) (tb : Tb) (n : Nat) (L : List (Bb × Bool)) (a r : Nat) : Nat → Nat → Option (List (Array Fs))
  | 0, _ => some []
  | fuel + 1, j => match strCA o tab tb n (Num.mkCell (a + (2 * j + 1) * r) r) L with
    | none => none
    | some F => match parts o tab tb n L a r fuel (j + 1) with
      | none => none
      | some X => some (F :: X)
/-- the strings of a cell cut into `o.k` equal parts; the half width of the cell must be a multiple of `o.k` -/
def strCK (o : Opt) (tab : Nat) (tb : Tb) (n : Nat) (C : Num.Cell) (L : List (Bb × Bool)) : Option (Array Fs) :=
  if o.k = 1 then strCA o tab tb n C L else
  if 0 < o.k ∧ 0 < C.rho / o.k ∧ C.rho / o.k * o.k = C.rho then match parts o tab tb n L C.rl (C.rho / o.k) o.k 0 with
    | none => none
    | some X => ((List.range (keysB L).length).mapM fun i => mrg n (X.map fun F => F.getD i f0).toArray).map List.toArray
  else none
end SigmaFifteen.Sx
