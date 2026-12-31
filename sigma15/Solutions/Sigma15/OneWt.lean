import Solutions.Sigma15.OneMod
/-! # Weights and trees (compiled, no Mathlib) -/
set_option autoImplicit false
namespace SigmaFifteen.One
/-- the quadtree of the boxes: level `k` has `16·2^k` parts in `w`, `4·2^k` in `λ` -/
abbrev Tree := Array (Array Node)
@[inline] def Tree.node (t : Tree) (k m i j : Nat) : Node := (t[k]!)[i * m + j]!
/-! ### Weights -/
/-- `a`, `a + c` and `c` in the bands, unit `2^-20` -/
def cA : Array Nat := #[1048404, 1043376, 905654, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def cU : Array Nat := #[1048576, 1046842, 977115, 483931, 419430, 419430, 349525, 349525, 308154, 299593, 262144, 262144]
/-- depth of the grid of atoms: `λ = (220·2^D + 9 j)/(256·2^D)`, `w = i/(48·2^D)` -/
def Dm : Nat := 18
@[noinline] def bA : Nat := 220 * 2 ^ Dm
@[noinline] def bB : Nat := 768 * 4 ^ Dm
@[noinline] def bC : Nat := 65536 * 4 ^ Dm * (768 * 4 ^ Dm)
/-- band of a grid point: `36 λ²(1+3w²)` rounded down (36 and more: outside the disk) -/
@[inline] def band (i j : Nat) : Nat :=
  let L := bA + 9 * j
  36 * (L * L) * (bB + i * i) / bC
@[inline] def cof (c : Array Nat) (b : Nat) : Nat := if b < 36 then 0 else c.getD (b - 36) 0
/-- weight and first moments, exact: units in `mkNode` -/
structure Wt where
  W : Nat
  M1 : Nat
  M2 : Nat
deriving Inhabited
@[inline] def Wt.add (a b : Wt) : Wt := ⟨a.W + b.W, a.M1 + b.M1, a.M2 + b.M2⟩
/-- a box `[i, i + z) × [j, j + z')` with one coefficient; `W, M1, M2`: integrals of `1`, `λ`, `λ w` against `λ dλ dw` -/
@[inline] def atom (c i j z z' : Nat) : Wt :=
  let L0 := bA + 9 * j
  let L1 := L0 + 9 * z'
  let q := (L1 - L0) * (L1 + L0)
  let t := (L1 - L0) * (L1 * L1 + L1 * L0 + L0 * L0)
  ⟨c * q * z, c * t * z, c * t * (z * (2 * i + z))⟩
/-- a square of side `2^d` inside of a block with a corner in a band below 40 -/
def wtS : Nat → Nat → Nat → Wt
  | 0, i, j =>
    if band (i + 1) (j + 1) < 36 then ⟨0, 0, 0⟩ else atom (cof cU (max 36 (band i j))) i j 1 1
  | d + 1, i, j =>
    let z := 2 ^ (d + 1)
    let b0 := band i j
    let b1 := band (i + z) (j + z)
    if b1 < 36 then ⟨0, 0, 0⟩ else
    if b0 = b1 then atom (cof cU b0) i j z z else
    ((wtS d i j).add (wtS d i (j + 2 ^ d))).add ((wtS d (i + 2 ^ d) j).add (wtS d (i + 2 ^ d) (j + 2 ^ d)))
/-- **Upper weights** (density `a + c` from above) of `[32 i, 32 (i + 2^d)) × [32 j, 32 (j + 2^d'))`; blocks of side 32 beginning in band 40 or more have one density. Only for `d' ≤ d`. -/
def wtU : Nat → Nat → Nat → Nat → Wt
  | 0, _, i, j =>
    let b0 := band (32 * i) (32 * j)
    if 40 ≤ b0 then atom (cof cU b0) (32 * i) (32 * j) 32 32 else wtS 5 (32 * i) (32 * j)
  | d + 1, d', i, j =>
    let z := 2 ^ (d + 1)
    let z' := 2 ^ d'
    let b0 := band (32 * i) (32 * j)
    let b1 := band (32 * (i + z)) (32 * (j + z'))
    if b1 < 36 then ⟨0, 0, 0⟩ else
    if b0 = b1 then atom (cof cU b0) (32 * i) (32 * j) (32 * z) (32 * z') else
    if d' = d + 1 then ((wtU d d i j).add (wtU d d i (j + 2 ^ d))).add ((wtU d d (i + 2 ^ d) j).add (wtU d d (i + 2 ^ d) (j + 2 ^ d)))
    else (wtU d d' i j).add (wtU d d' (i + 2 ^ d) j)

/-- integer square root, rounded up -/
def sqU (n : Nat) : Nat := isq n + 1
/-- The boxes of the tree `s` of level `k`: `16·2^k` parts in `w`, `4·2^k` parts of the strip `[1 - (9/64)/2^s, 1]` in `λ`; first atom of column `j` -/
@[inline] def colJ (s k j : Nat) : Nat := 4 * 2 ^ Dm - 4 * 2 ^ (Dm - s) + j * 2 ^ (Dm - s - k)
/-- a node from its exact weight; box `i, j` of level `k` -/
def mkNode (s k i j : Nat) (w : Wt) : Node :=
  if w.W = 0 then ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ else
  -- weight = W / (2 · 2^16 4^D · 48 2^D · 2^20), first moments M1 / (3 · 2^24 8^D · 48 2^D · 2^20), M2 / (3 · 2^24 8^D · 2 · 48^2 4^D · 2^20)
  let W := w.W * 2 ^ 50 / (96 * 2 ^ (36 + 3 * Dm)) + 1
  let lam := w.M1 * 2 * 2 ^ 25 / (3 * 2 ^ (8 + Dm) * w.W)
  let wv := w.M2 * 2 ^ 25 / (96 * 2 ^ Dm * w.M1)
  let e := Dm - k
  let l0 := (220 * 2 ^ Dm + 9 * colJ s k j) * 2 ^ 25 / 2 ^ (8 + Dm)
  let l1 := (220 * 2 ^ Dm + 9 * colJ s k (j + 1)) * 2 ^ 25 / 2 ^ (8 + Dm) + 1
  let w0 := i * 2 ^ e * 2 ^ 25 / (48 * 2 ^ Dm)
  let w1 := (i + 1) * 2 ^ e * 2 ^ 25 / (48 * 2 ^ Dm) + 1
  let el := max (l1 - lam) (lam - l0)
  let ev := max (w1 - wv) (wv - w0)
  let f := (lam + el) * ev / 2 ^ 25 + 1
  let y2 := lam * wv
  let m2 := lam * lam + 3 * (y2 * y2) / 2 ^ 50
  let mu := lam + 3 * (y2 * wv) / 2 ^ 50
  let rho := sqU (el * el + 3 * ((el * wv / 2 ^ 25 + 1 + f) * (el * wv / 2 ^ 25 + 1 + f)))
  ⟨W, lam, wv, el, f, rho, sqU m2 + rho + 1, m2, mu, 3⟩

/-- all levels, from exact weights of the finest one -/
def levels (s : Nat) : Nat → Array Wt → Array (Array Node) → Array (Array Node)
  | 0, A, T => T.push (A.mapIdx fun q w => mkNode s 0 (q / 4) (q % 4) w)
  | k + 1, A, T =>
    let m := 4 * 2 ^ (k + 1)
    let T := T.push (A.mapIdx fun q w => mkNode s (k + 1) (q / m) (q % m) w)
    let B := Array.ofFn (n := 64 * 4 ^ k) fun q =>
      let i := q.val / (m / 2); let j := q.val % (m / 2)
      ((A[2 * i * m + 2 * j]!).add (A[2 * i * m + 2 * j + 1]!)).add ((A[(2 * i + 1) * m + 2 * j]!).add (A[(2 * i + 1) * m + 2 * j + 1]!))
    levels s k B T
def leaves (s lev : Nat) : Array Wt :=
  let m := 4 * 2 ^ lev
  let ts := (List.range 16).map fun a => Task.spawn fun _ => Array.ofFn (n := 4 * 4 ^ lev) fun q =>
    wtU (Dm - 5 - lev) (Dm - 5 - s - lev) ((a * 2 ^ lev + q.val / m) * 2 ^ (Dm - 5 - lev)) (colJ s lev (q.val % m) / 32)
  ts.foldl (fun A t => A ++ t.get) #[]
/-- needs `s + lev + 5 ≤ Dm` -/
def mkTree (s lev : Nat) : Tree := (levels s lev (leaves s lev) #[]).reverse

/-! ### `M` and the constant: densities `a` and `c` from below -/
structure Wm where
  a : Nat
  aw : Nat
deriving Inhabited
@[inline] def Wm.add (x y : Wm) : Wm := ⟨x.a + y.a, x.aw + y.aw⟩
/-- lower weights: density `a` -/
def wtM : Nat → Nat → Nat → Wm
  | 0, i, j => if band i j < 36 then ⟨0, 0⟩ else
    let w := (atom (cof cA (band (i + 1) (j + 1))) i j 1 1).W; ⟨w, w * (2 * i + 1)⟩
  | d + 1, i, j =>
    let z := 2 ^ (d + 1)
    let b0 := band i j
    let b1 := band (i + z) (j + z)
    if b1 < 36 || 39 ≤ b0 then ⟨0, 0⟩ else
    if b0 = b1 then let w := (atom (cof cA b0) i j z z).W; ⟨w, w * (2 * i + z)⟩ else
    ((wtM d i j).add (wtM d i (j + 2 ^ d))).add ((wtM d (i + 2 ^ d) j).add (wtM d (i + 2 ^ d) (j + 2 ^ d)))
def cC (b : Nat) : Nat := cof cU b - cof cA b
/-- the constant: density `c` from below, down to squares of side `2^e` -/
def wtC (e : Nat) : Nat → Nat → Nat → Nat
  | 0, i, j =>
    let b0 := band i j
    let b1 := band (i + 2 ^ e) (j + 2 ^ e)
    if b0 < 36 || b0 + 1 < b1 then 0 else (atom (min (cC b0) (cC b1)) i j (2 ^ e) (2 ^ e)).W
  | d + 1, i, j =>
    let z := 2 ^ (d + 1 + e)
    let b0 := band i j
    let b1 := band (i + z) (j + z)
    if b1 < 36 then 0 else
    if b0 = b1 then (atom (cC b0) i j z z).W else
    wtC e d i j + wtC e d i (j + 2 ^ (d + e)) + (wtC e d (i + 2 ^ (d + e)) j + wtC e d (i + 2 ^ (d + e)) (j + 2 ^ (d + e)))
/-- unit `2^-40` of the density, area in `PQ` -/
def mkC (e : Nat) : Nat :=
  let ts := (List.range 64).map fun a => Task.spawn fun _ => wtC e (Dm - e) (a / 4 * 2 ^ Dm) (a % 4 * 2 ^ Dm)
  (ts.foldl (fun s t => s + t.get) 0) * 2 ^ 40 / (96 * 2 ^ (36 + 3 * Dm))
def mkMNode (k i : Nat) (w : Wm) : MNode :=
  if w.a = 0 then ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ else
  let W := w.a * 2 ^ 50 / (96 * 2 ^ (36 + 3 * Dm))
  let wv := w.aw * 2 ^ 25 / (96 * 2 ^ Dm * w.a)
  let e := Dm - k
  let w0 := i * 2 ^ e * 2 ^ 25 / (48 * 2 ^ Dm)
  let w1 := (i + 1) * 2 ^ e * 2 ^ 25 / (48 * 2 ^ Dm) + 1
  let ev := max (w1 - wv) (wv - w0)
  let q := Nat.sqrtB (2 ^ 100 + 3 * (wv * wv) * 2 ^ 50)
  let ze := 7 * (ev * ev) / 2 ^ 16 + 1
  ⟨W, 2 ^ 100 / q, 2 ^ 75 * wv / q, wv, ev, ze, ev * 1732051 / 1000000 + 2 + ze / 512, 2⟩
where
  Nat.sqrtB (n : Nat) : Nat := isq.go n (n.log2 / 2 + 1) 0
def levelsM : Nat → Array Wm → Array (Array MNode) → Array (Array MNode)
  | 0, A, T => T.push (A.mapIdx fun q w => mkMNode 0 q w)
  | k + 1, A, T => levelsM k (Array.ofFn (n := 16 * 2 ^ k) fun q => (A[2 * q.val]!).add A[2 * q.val + 1]!) (T.push (A.mapIdx fun q w => mkMNode (k + 1) q w))
/-- columns of the finest level of `M` -/
def leavesM (lev : Nat) : Array Wm :=
  let ts := (List.range 16).map fun a => Task.spawn fun _ => Array.ofFn (n := 2 ^ lev) fun q =>
    (List.range (4 * 2 ^ lev)).foldl (fun s j => s.add (wtM (Dm - lev) ((a * 2 ^ lev + q.val) * 2 ^ (Dm - lev)) (j * 2 ^ (Dm - lev)))) ⟨0, 0⟩
  ts.foldl (fun A t => A ++ t.get) #[]

end SigmaFifteen.One
