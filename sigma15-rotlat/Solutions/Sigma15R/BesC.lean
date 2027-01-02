/-! # Scans of Bessel series: the program (integers only, nothing imported)

Units: angles in turns, `2^-62`; `cos`, `sin` `2^-30`; Bessel values `2^-33`; coefficients of the series `2^-24`; sums `2^-30`. A distance is `j / 2^e`. -/
set_option autoImplicit false
namespace SigmaFifteen.Bes

/-- `⌊a b / 2^k⌋`, with machine words if the factors are small -/
@[inline] def ms (a b : Int) (k : Nat) : Int :=
  if -2147483648 ≤ a && a ≤ 2147483647 && -2147483648 ≤ b && b ≤ 2147483647 && k < 64 then ((a.toInt64 * b.toInt64) >>> (Int.ofNat k).toInt64).toInt else (a * b) >>> k

/-! ### Angles -/
def C1 : Int := 1152920148139012899
def S1 : Int := 1768558744408523
/-- `2 π`, unit `2^-28` -/
def PI2 : Int := 1686629713
/-- `(cos, sin)` of `i / 4096` turns, unit `2^-60` -/
def rot : Nat → Int × Int
  | 0 => (1152921504606846976, 0)
  | n + 1 => let p := rot n; ((p.1 * C1 - p.2 * S1) >>> 60, (p.2 * C1 + p.1 * S1) >>> 60)
/-- `n` further entries from the value `p` on -/
def tabA : Nat → Int × Int → Array (Int × Int) → Array (Int × Int)
  | 0, _, A => A
  | n + 1, p, A => tabA n ((p.1 * C1 - p.2 * S1) >>> 60, (p.2 * C1 + p.1 * S1) >>> 60) (A.push (p.1 >>> 30, p.2 >>> 30))
def tab : Array (Int × Int) := tabA 4096 (rot 0) #[]
/-- `(cos, sin)` of the angle `t` -/
def cs (tb : Array (Int × Int)) (t : Nat) : Int × Int :=
  let p := tb[(t >>> 50) % 4096]!
  let d := ms (Int.ofNat ((t % 1125899906842624) >>> 20)) PI2 40
  let c := 1073741824 - ms d d 31
  (ms p.1 c 30 - ms p.2 d 30, ms p.2 c 30 + ms p.1 d 30)
/-- the angle `T j` -/
@[inline] def ang (T j : Nat) : Nat := (T.toUInt64 * j.toUInt64).toNat % 4611686018427387904

/-! ### Shells -/
/-- a shell: `N`; turns per unit length (`2^-62`), `1 / √(π k)` (`2^-31`), `1 / (8 k)` (`2^-35`); bound of the second derivative without `1 / √r` (`2^-10`), bound of the amplitude without it (`2^-40`) -/
structure Sh where
  N : Nat
  T : Nat
  a : Int
  i : Int
  d : Nat
  g : Nat
deriving Inhabited
/-- **the numbers of a shell are right** (`kl`, `kh`: bounds of the wave number, unit `2^-40`) -/
def shOK (s : Sh) (kl kh : Nat) : Bool :=
  4 ≤ s.N && s.N ≤ 40000 && 12 * s.T ^ 2 ≤ s.N * 2 ^ 124 && s.N * 2 ^ 124 ≤ 12 * (s.T + 1) ^ 2 &&
  100 ≤ s.a && 100 ≤ s.i &&
  (s.a - 16) ^ 4 * s.N * 9869604402 * 10 ^ 28 ≤ 5641896 ^ 4 * 3 * 2 ^ 124 * 10 ^ 9 && 5641896 ^ 4 * 3 * 2 ^ 124 * 10 ^ 9 ≤ (s.a + 16) ^ 4 * s.N * 9869604401 * 10 ^ 28 &&
  (s.i - 2) ^ 2 * 64 * s.N * 9869604402 ≤ 3 * 2 ^ 70 * 10 ^ 9 && 3 * 2 ^ 70 * 10 ^ 9 ≤ (s.i + 2) ^ 2 * 64 * s.N * 9869604401 &&
  3 * 10 ^ 9 * kl ^ 2 ≤ 9869604401 * s.N * 2 ^ 80 && 9869604402 * s.N * 2 ^ 80 ≤ 3 * 10 ^ 9 * kh ^ 2 && 2 * 63 * 2 ^ 40 < 111 * kl &&
  8192 ^ 2 * kh ^ 3 * (111 * kl) ^ 2 ≤ 100 * s.d ^ 2 * (111 * kl - 2 * 63 * 2 ^ 40) ^ 2 * 2 ^ 120 &&
  8145 ^ 2 * 2 ^ 120 ≤ 10 ^ 8 * s.g ^ 2 * kl
/-- the first two values at the distance `j / 2^e`; `w = 1 / √r` (`2^-33`), `q = 1 / r` (`2^-36`); `T` : turns between neighboring `j`; last `1 / (8 x)` (`2^-40`) -/
@[inline] def j01 (tb : Array (Int × Int)) (s : Sh) (e j : Nat) (w q : Int) : Int × Int × Int :=
  let p := cs tb (ang (s.T >>> e) j)
  let A := ms s.a w 29
  let I := ms s.i q 31
  let x := p.1 + p.2
  let y := p.1 - p.2
  (ms A (x - ms y I 40) 32, ms A (3 * ms x I 40 - y) 32, I)
/-- one shell added to the sums of all modes: `l = 2 (m + 1) / x`, `dl = 2 / x` (`2^-31`) -/
def row (dl : Int) : Int → Int → Int → List Int → List Int → List Int
  | l, v, v', a :: as, c :: cs => (a + c * v) :: row dl (l + dl) v' (ms l v' 31 - v) as cs
  | _, _, _, _, _ => []

/-! ### Packed numbers -/
/-- the number with the digits `l` in base `2^w` -/
def pack (w : Nat) (l : List Int) : Int := l.foldr (fun d x => d + x <<< w) 0
/-- `n` signed digits; `o` is `2^(w-1)` in every place -/
def digN (w : Nat) (h : Int) : Nat → Nat → List Int
  | 0, _ => []
  | n + 1, x => (Int.ofNat (x % 2 ^ w) - h) :: digN w h n (x >>> w)
/-- the same by halves -/
def digT (w : Nat) (h : Int) : Nat → Nat → Nat → List Int
  | 0, n, x => digN w h n x
  | f + 1, n, x => if n ≤ 4 then digN w h n x else
    let a := n / 2; let y := x >>> (w * a)
    digT w h f a (x - y <<< (w * a)) ++ digT w h f (n - a) y
def dig (w n : Nat) (o x : Int) : List Int := digT w (2 ^ (w - 1)) 10 n (x + o).toNat
def ones (w n : Nat) : Int := pack w (List.replicate n (2 ^ (w - 1)))

/-! ### Roots -/
def nwt (X : Nat) : Nat → Nat → Nat
  | 0, x => x
  | f + 1, x => nwt X f ((x + X / x) / 2)
/-- a number near the root of `X`, from a first guess -/
def isq (X : Nat) : Nat := nwt X 7 (2 ^ (Nat.log2 X / 2 + 1))

/-! ### Data -/
/-- The pair series at all nodes of `z`. -/
structure Pr where
  sh : List Sh
  /-- for each shell and each mode the coefficients at all nodes, packed (`72` bits) -/
  cp : List (List Int)
  /-- number of nodes -/
  n : Nat
  /-- constants of the nodes, unit `2^-24` -/
  c0 : List Int
  /-- bounds of the second derivatives in `r` without `1 / √r`, whole numbers -/
  dd : List Nat
  /-- errors of the values at the nodes, unit `2^-30` -/
  er : List Nat
  NM : Nat
  /-- `∑ |c| g`, unit `2^-64` -/
  ev : List Nat

/-- a one-partner series: shells with coefficients, constant, bound of the second derivative without `1 / √r`, error of a value (`2^-30`) -/
structure On where
  l : List (Sh × Int)
  c0 : Int
  dd : Nat
  er : Nat

/-- what depends on the distance only: `w`, `q` -/
def wOf (e j : Nat) : Nat := isq (2 ^ (66 + e) / j)
def wOK (e j w : Nat) : Bool := w * w * j ≤ 2 ^ (66 + e) && 2 ^ (66 + e) ≤ (w + 1) * (w + 1) * j

/-! ### One partner -/
def sumO (tb : Array (Int × Int)) (e j : Nat) (w q : Int) : List (Sh × Int) → Int → Int
  | [], a => a
  | (s, c) :: l, a => sumO tb e j w q l (a + ms c (j01 tb s e j w q).1 29)
/-- upper bound of the series at `j / 2^e`, unit `2^-30` -/
def valO (tb : Array (Int × Int)) (O : On) (e j : Nat) : Int :=
  let w := wOf e j
  if wOK e j w then (sumO tb e j w (Int.ofNat (2 ^ (36 + e) / j)) O.l 0) * 4 + O.c0 * 64 + O.er else O.c0 * 64 + O.er * 2 ^ 20
/-- loss between two nodes at the distance `2^-e`, for distances beyond `R0` with `w0 = 2^40 / √R0` rounded up; unit `2^-30` -/
def loss (dd w0 e : Nat) : Nat := (dd * w0) / 2 ^ (2 * e + 13) + 1
/-- all nodes `j, …, j + n` are at most `t` -/
def scanO (tb : Array (Int × Int)) (O : On) (e : Nat) (t : Int) : Nat → Nat → Bool
  | 0, j => valO tb O e j ≤ t
  | n + 1, j => valO tb O e j ≤ t && scanO tb O e t n (j + 1)

/-! ### Pairs at one distance -/
def accs (tb : Array (Int × Int)) (e j : Nat) (w q : Int) : List Sh → List (List Int) → List Int → List Int
  | s :: l, c :: cs, a => let p := j01 tb s e j w q; let dl := p.2.2 >>> 5
    accs tb e j w q l cs (row dl dl p.1 p.2.1 a c)
  | _, _, a => a
def up1 (m : Nat) (C : Int) (s : Int × Nat) (d : Int) : Int × Nat := let g := d >>> 27; (s.1 + g * C, s.2 + (m * m + 1) * g.natAbs)
/-- the sums over the modes: for each node the packed values at the angles, and `∑ (m² + 1) |G|` -/
def modes (n : Nat) (o : Int) : Nat → List Int → List Int → List (Int × Nat) → List (Int × Nat)
  | m, C :: Cs, a :: as, st => modes n o (m + 1) Cs as (List.zipWith (up1 m C) st (dig 72 n o a))
  | _, _, _, st => st
/-- packed cosines `cos (π m a / 512)`, `a = a0, …, 512` -/
def cosP (tb : Array (Int × Int)) (a0 m : Nat) : Int := pack 96 ((List.range (513 - a0)).map fun a => (tb[(4 * m * (a0 + a)) % 4096]!).1)
/-- all nodes at a distance: values at the angles (upper bounds, unit `2^-30`, without the loss in `r`) -/
def vals (na : Nat) (o : Int) : List (Int × Nat) → List Int → List Nat → List (List Int)
  | s :: st, c :: cs, e :: es => (let b : Int := c * 64 + (e + (s.2 * 5054) / 2 ^ 30 + 2 : Nat); (dig 96 na o s.1).map fun d : Int => (d >>> 30 + b : Int)) :: vals na o st cs es
  | _, _, _ => []
/-- what is computed once -/
structure Pre where
  tb : Array (Int × Int)
  a0 : Nat
  o1 : Int
  o2 : Int
  C : List Int
def mkPre (P : Pr) (a0 : Nat) : Pre := let tb := tab; ⟨tb, a0, ones 72 P.n, ones 96 (513 - a0), (List.range (P.NM + 1)).map (cosP tb a0)⟩
def valsP (P : Pr) (X : Pre) (e j : Nat) : Option (List (List Int)) :=
  let w := wOf e j
  if wOK e j w then
    let A := accs X.tb e j w (Int.ofNat (2 ^ (36 + e) / j)) P.sh P.cp (List.replicate (P.NM + 1) 0)
    some (vals (513 - X.a0) X.o2 (modes P.n X.o1 0 X.C A (List.replicate P.n (0, 0))) P.c0 P.er)
  else none

/-! ### Scans of pairs -/
/-- all values at a distance are at most `t - s` (`t`: one bound for each node) -/
def leAll (s : Int) : List (List Int) → List Int → Bool
  | v :: vs, t :: ts => (let b := t - s; v.all fun x => x ≤ b) && leAll s vs ts
  | [], [] => true
  | _, _ => false
/-- `s j` bounds everything that depends on `r` only -/
def scanP (P : Pr) (X : Pre) (s : Nat → Int) (e : Nat) (t : List Int) : Nat → Nat → Bool
  | 0, j => match valsP P X e j with | some v => leAll (s j) v t | none => false
  | n + 1, j => (match valsP P X e j with | some v => leAll (s j) v t | none => false) && scanP P X s e t n (j + 1)

/-- a table of the one-partner series at the points `k / 2^g`, `k ≥ k0`: between two points the series is at most the larger entry; `mx` bounds all of them -/
structure STab where
  g : Nat
  k0 : Nat
  A : Array Int
  mx : Int
def fillS (tb : Array (Int × Int)) (O : On) (g : Nat) (ls : Int) : Nat → Nat → Array Int → Array Int
  | 0, _, A => A
  | n + 1, k, A => fillS tb O g ls n (k + 1) (A.push (valO tb O g k + ls))
def mkS (tb : Array (Int × Int)) (O : On) (g k0 n : Nat) (ls : Int) : STab := let A := fillS tb O g ls n k0 #[]; ⟨g, k0, A, A.foldl max (-(2 ^ 60))⟩
/-- the entries `i, …, i + n` are at most `b` -/
def rle (A : Array Int) (b : Int) : Nat → Nat → Bool
  | 0, i => A.getD i (2 ^ 60) ≤ b
  | n + 1, i => A.getD i (2 ^ 60) ≤ b && rle A b n (i + 1)

/-- `S (opp r z φ) + P ≤ b` in the box `[p, p + 2 dp] x [z, z + 2 dz]` (`2^-62` turns, `2^-40`); `P` is at most the bilinear function with the four corner values -/
def box (tb : Array (Int × Int)) (S : STab) (R : Nat) (b : Int) : Nat → Nat → Nat → Nat → Nat → Int → Int → Int → Int → Bool
  | f, p, dp, z, dz, v00, v01, v10, v11 =>
    let v := max (max v00 v01) (max v10 v11)
    v + S.mx ≤ b || (
      let zm : Int := Int.ofNat (z + dz); let Ri : Int := Int.ofNat R
      let q := Ri * Ri + zm * zm; let u := 2 * Ri * zm
      let X0 := (q - (u * ((cs tb p).1 + 16)) >>> 30 - 1).toNat; let X1 := (q - (u * ((cs tb (p + 2 * dp)).1 - 16)) >>> 30 + 1).toNat
      let s0 := isq X0 - 1; let s1 := isq X1 + 1
      let i0 := (s0 - dz) >>> (40 - S.g); let i1 := (s1 + dz) >>> (40 - S.g) + 1
      (s0 * s0 ≤ X0 && X1 ≤ s1 * s1 && S.k0 ≤ i0 && rle S.A (b - v) (i1 - i0) (i0 - S.k0)) ||
      match f with
      | 0 => false
      | f + 1 => dp % 2 == 0 && dz % 2 == 0 && (
        let a0 := (v00 + v01) >>> 1 + 1; let a1 := (v10 + v11) >>> 1 + 1; let c0 := (v00 + v10) >>> 1 + 1; let c1 := (v01 + v11) >>> 1 + 1; let m := (a0 + a1) >>> 1 + 1
        box tb S R b f p (dp / 2) z (dz / 2) v00 a0 c0 m && box tb S R b f p (dp / 2) (z + dz) (dz / 2) a0 v01 m c1 &&
        box tb S R b f (p + dp) (dp / 2) z (dz / 2) c0 m v10 a1 && box tb S R b f (p + dp) (dp / 2) (z + dz) (dz / 2) m c1 a1 v11))
/-- the cells of the angle for two neighboring nodes of `z` -/
def angs (tb : Array (Int × Int)) (S : STab) (R f : Nat) (b : Int) (z dz : Nat) : Nat → List Int → List Int → Bool
  | a, x :: x' :: xs, y :: y' :: ys => box tb S R b f (a * 2 ^ 52) (2 ^ 51) z dz x y x' y' && angs tb S R f b z dz (a + 1) (x' :: xs) (y' :: ys)
  | _, [_], [_] => true
  | _, _, _ => false
/-- a cell of `z`: number of its first node, left end, half width (`2^-40`), bound (`2^-30`) -/
structure Zc where
  i : Nat
  z : Nat
  dz : Nat
  t : Int
def cells (X : Pre) (S : STab) (R f : Nat) (s : Int) (v : List (List Int)) (l : List Zc) : Bool :=
  l.all fun c => angs X.tb S R f (c.t - s) c.z c.dz X.a0 (v.getD c.i []) (v.getD (c.i + 1) [])
/-- the joint scan -/
def scanJ (P : Pr) (X : Pre) (S : STab) (s : Nat → Int) (e f : Nat) (l : List Zc) : Nat → Nat → Bool
  | 0, j => match valsP P X e j with | some v => cells X S (j <<< (40 - e)) f (s j) v l | none => false
  | n + 1, j => (match valsP P X e j with | some v => cells X S (j <<< (40 - e)) f (s j) v l | none => false) && scanJ P X S s e f l n (j + 1)

/-! ### Making the data from the coefficients (nothing here is trusted: `shOK` and the like check the result) -/
/-- `10^20 π²` -/
def P2 : Nat := 986960440108935861883
def kl0 (N : Nat) : Nat := isq (P2 * N * 2 ^ 80 / (3 * 10 ^ 20)) - 40000
def mkSh (N : Nat) : Sh :=
  let T := isq (N * 2 ^ 124 / 12)
  let r := isq (isq (5641896 ^ 4 * 3 * 2 ^ 124 * 10 ^ 20 / (10 ^ 28 * P2 * N)))
  let i := isq (2 ^ 70 * 3 * 10 ^ 20 / (64 * P2 * N))
  let kl := kl0 N                                            -- the wave number, unit `2^-40`
  let k := kl + 80000
  let rk := isq (k * 2 ^ 40) + 1                             -- its root
  let x := 111 * kl / 2                                      -- the least argument
  ⟨N, T, r, i, (k * rk * 8 * x) / (10 * 2 ^ 70 * (x - 63 * 2 ^ 40)) + 2, (8145 * 2 ^ 80) / (10000 * isq (kl * 2 ^ 40)) + 2⟩
def shsOK (l : List Sh) : Bool := l.all fun s => shOK s (kl0 s.N) (kl0 s.N + 80000)
def isum (l : List Nat) : Nat := l.foldl (· + ·) 0
def mkOn (c0 : Int) (l : List (Nat × Int)) : On :=
  let L := l.map fun t => (mkSh t.1, t.2)
  ⟨L, c0, isum (L.map fun t => t.2.natAbs * t.1.d) / 2 ^ 34 + 1, isum (l.map fun t => t.2.natAbs) * 3222 / 2 ^ 24 + 4 * L.length + 1⟩
/-- `Ns`: shells; `c0`: constants of the nodes; `c z`: the coefficients at the node `z`, shell by shell, `NM + 1` modes each -/
def mkPr (NM : Nat) (Ns : List Nat) (c0 : List Int) (c : Array (Array Int)) : Pr :=
  let n := c.size; let M := NM + 1; let sh := Ns.map mkSh; let zs := List.range n
  let sums := zs.map fun z => (List.range Ns.length).map fun s => isum ((List.range M).map fun m => (c[z]![s * M + m]!).natAbs)
  ⟨sh, (List.range Ns.length).map fun s => (List.range M).map fun m => pack 72 (zs.map fun z => c[z]![s * M + m]!), n, c0,
    sums.map fun l => isum (List.zipWith (fun a (s : Sh) => a * s.d) l sh) / 2 ^ 34 + 1, sums.map fun l => isum l * 3222 / 2 ^ 24 + 200, NM, sums.map fun l => isum (List.zipWith (fun a (s : Sh) => a * s.g) l sh)⟩
/-- **the data of a pair series are right** -/
def prOK (NM : Nat) (Ns : List Nat) (c0 : List Int) (c : Array (Array Int)) : Bool :=
  NM ≤ 60 && c0.length == c.size && shsOK (Ns.map mkSh) &&
  (List.range c.size).all fun z => isum ((List.range Ns.length).map fun s => isum ((List.range (NM + 1)).map fun m => (c[z]![s * (NM + 1) + m]!).natAbs)) ≤ 2 ^ 34

/-! ### Blocks of distances. A block is `[j / 2^e, (j + n) / 2^e]`; bounds `t` in units `2^-16` -/
/-- `2^40 / √(p / 2^q)`, rounded up -/
def wf (p q : Nat) : Nat := isq (2 ^ (80 + q) / p) + 1
def wfOK (p q w : Nat) : Bool := 111 * 2 ^ q ≤ 2 * p && 2 ^ (80 + q) ≤ w * w * p
/-- one partner -/
def blkO (O : On) (t : Int) (e j n : Nat) : Bool :=
  let p := 4 * j - 2 ^ e; let w := wf p (e + 2)
  wfOK p (e + 2) w && 0 < n && j + n ≤ 2 ^ 24 && scanO tab O e (t * 2 ^ 14 - Int.ofNat (loss O.dd w e)) n j
def evO (O : On) : Nat := isum (O.l.map fun t => t.2.natAbs * t.1.g)
/-- one partner, all distances from `j / 2^e` on -/
def tailO (O : On) (t : Int) (e j : Nat) : Bool :=
  let w := wf j e
  wfOK j e w && 1000 * 2 ^ e ≤ j && O.c0 * 2 ^ 80 + Int.ofNat (evO O * w) ≤ t * 2 ^ 88
/-- one partner and one corner of a pair, for all nodes of `z` with the bounds `t`; `s0`: a constant that is added -/
def blkP (P : Pr) (O : On) (a0 : Nat) (s0 : Int) (t : List Int) (e j n : Nat) : Bool :=
  let p := 4 * j - 2 ^ e; let w := wf p (e + 2)
  wfOK p (e + 2) w && 0 < n && j + n ≤ 2 ^ 24 &&
  scanP P (mkPre P a0) (fun i => valO tab O e i) e ((List.range P.n).map fun z => (t.getD z 0 - s0) * 2 ^ 14 - Int.ofNat (loss (O.dd + P.dd.getD z 0) w e)) n j
/-- `k` partners and a pair, all distances from `j / 2^e` on -/
def tailP (P : Pr) (O : On) (k : Nat) (t : List Int) (e j : Nat) : Bool :=
  let w := wf j e
  wfOK j e w && 1000 * 2 ^ e ≤ j &&
  (List.range P.n).all fun z => (Int.ofNat k * O.c0 + P.c0.getD z 0) * 2 ^ 80 + Int.ofNat ((k * evO O + P.ev.getD z 0) * w) ≤ t.getD z 0 * 2 ^ 88
/-- the joint scan; cells `(i, z0, z1, t)`: number of the first node, ends in units `2^-28`, bound -/
def blkJ (P : Pr) (O : On) (l : List (Nat × Nat × Nat × Int)) (e f g j n : Nat) : Bool :=
  let p := 4 * j - 2 ^ e; let w := wf p (e + 2)
  let k0 := p * 2 ^ g / 2 ^ (e + 2); let m := (j + n + 4 * 2 ^ e) * 2 ^ g / 2 ^ e + 2 - k0; let w' := wf k0 g
  wfOK p (e + 2) w && wfOK k0 g w' && 0 < n && j + n ≤ 2 ^ 24 && k0 + m ≤ 2 ^ 24 && e ≤ 40 && g ≤ 40 && P.n ≤ P.dd.length &&
  l.all (fun c => c.1 + 1 < P.n && c.2.1 < c.2.2.1 && c.2.2.1 ≤ 2 ^ 30) &&
  scanJ P (mkPre P 248) (mkS tab O g k0 (m + 1) (Int.ofNat (loss O.dd w' g))) (fun i => valO tab O e i) e f
    (l.map fun c => ⟨c.1, c.2.1 * 2 ^ 12, (c.2.2.1 - c.2.1) * 2 ^ 11, c.2.2.2 * 2 ^ 14 - Int.ofNat (loss (2 * O.dd + max (P.dd.getD c.1 0) (P.dd.getD (c.1 + 1) 0)) w e)⟩) n j
/-- the blocks `(e, j, n)` cover everything from `j0 / 2^e0` to `j1 / 2^e1` -/
def chain (e1 j1 : Nat) : Nat → Nat → List (Nat × Nat × Nat) → Bool
  | e0, j0, [] => j1 * 2 ^ e0 ≤ j0 * 2 ^ e1
  | e0, j0, b :: l => b.2.1 * 2 ^ e0 ≤ j0 * 2 ^ b.1 && chain e1 j1 b.1 (b.2.1 + b.2.2) l
/-- coefficients in a finer unit `2^-(24 + u)`, rounded -/
def rnd (u : Nat) (l : List (Nat × Int)) : List (Nat × Int) := l.map fun t => (t.1, Int.shiftRight t.2 u)
/-- integers written in a string: seven characters each, digits `code - 36` in base 56, lowest first, offset `56^7 / 2` -/
def decS (s : String) : Array Int :=
  let b := s.toUTF8
  Array.ofFn (n := b.size / 7) fun i => let d := fun k => (b.get! (7 * i.1 + k)).toNat - 36
    Int.ofNat (d 0 + 56 * (d 1 + 56 * (d 2 + 56 * (d 3 + 56 * (d 4 + 56 * (d 5 + 56 * d 6)))))) - 863547424768
/-- pairs of a natural number and an integer -/
def decP (s : String) : List (Nat × Int) := let a := decS s; (List.range (a.size / 2)).map fun i => (a[2 * i]!.toNat, a[2 * i + 1]!)
def rnd0 (u : Nat) (c0 : Int) (l : List (Nat × Int)) : Int := Int.shiftRight c0 u + 1 + Int.ofNat l.length
end SigmaFifteen.Bes
