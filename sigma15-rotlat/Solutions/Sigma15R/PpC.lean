import Solutions.Sigma15R.PrF
import Solutions.Sigma15R.BesW
/-! # Polynomial side of the pairs: local Taylor polynomials of a trigonometric polynomial (program, no Mathlib)

`TP p0 l x ψ = p0 + ∑ c cos (phs a b m x ψ) + d sin (phs a b m x ψ)` with about 380,000 waves `(a, b, m)`.
Near a center `(X₁, X₂, ψ₀)`: a polynomial of degree 7 in `u = 256 (x₁ - X₁)`, `v = 512 (x₂ - X₂)`, `w = 2^hs (ψ - ψ₀)`, all in `[-1, 1]`.
Three separable sums: over `m` (`slice`), over `b` (`row`), over `a` (`base`); all are sums `dot2` in machine integers.
Soundness: `PpS*.lean`. -/
set_option autoImplicit false
namespace SigmaFifteen.FarR.Pair
open SigmaFifteen.FarR.OneB (I64)

open SigmaFifteen.Bes (WD)
deriving instance DecidableEq for SigmaFifteen.Bes.WD

namespace Pp
/-! ## Angles: `cos (π j / 65536)` in units `2^-50` -/
def Pi60 : Nat := 3622009729038561421
/-- Taylor sum of the cosine, `y2 = y^2`, unit `2^-80` -/
def cosG (y2 : Int) : Nat → Nat → Int → Int → Int
  | 0, _, _, s => s
  | f + 1, i, t, s => let t := -(t * y2) / (1208925819614629174706176 * ((2 * i + 1) * (2 * i + 2) : Nat)); cosG y2 f (i + 1) t (s + t)
def cosV (j : Nat) : Int :=
  let y : Int := (Pi60 * j * 16 : Nat)
  (cosG (y * y / 1208925819614629174706176) 22 0 1208925819614629174706176 1208925819614629174706176 + 536870912) / 1073741824
def cosH : Array Int := Array.ofFn (n := 65537) fun j => cosV j.1
/-- any angle -/
def cs (j : Nat) : Int := let i := j % 131072; if i ≤ 65536 then cosH[i]! else cosH[131072 - i]!
/-- the angle `i / 2^16 · π`, reduced -/
def ang (i : Int) : Nat := (i % 131072).toNat

/-! ## Tables `(i θ)^k / k! · exp (i π j / 65536)`, units `2^-26` -/
/-- `θ^k / k!`, `θ` and the result in units `2^-50` -/
def pw (th : Nat) : Nat → Nat
  | 0 => 1125899906842624
  | k + 1 => pw th k * th / (1125899906842624 * (k + 1))
/-- rounding from `2^-100` to `2^-26` -/
def rn (x : Int) : Int64 := Int64.ofInt ((x + 9444732965739290427392) / 18889465931478580854784)
/-- `th` of the three variables -/
def th1 (a : Nat) : Nat := Pi60 * a / 262144
def th2 (b : Nat) : Nat := Pi60 * b / 524288
def th3 (hs m : Nat) : Nat := m * 2 ^ (50 - hs)

/-! ## Sums -/
/-- `z + ∑_{i < n} A[oa + i] C[oc + i] + B[oa + i] D[oc + i]` -/
def dot2 (A B C D : Array Int64) : Nat → Nat → Nat → Int64 → Int64
  | _, _, 0, z => z
  | oa, oc, n + 1, z => dot2 A B C D (oa + 1) (oc + 1) n (z + (A[oa]! * C[oc]! + B[oa]! * D[oc]!))
/-- rounded shift -/
@[inline] def rs (s : Nat) (x : Int64) : Int64 := (x + (1 <<< Int64.ofNat (s - 1))) >>> Int64.ofNat s
def lsum {α : Type} (f : α → Nat) (l : List α) : Nat := l.foldl (fun s o => s + f o) 0
/-- `∑ |A[o + i]| + |B[o + i]| ≤ 2^37 - 2^12` -/
def absS (A B : Array Int64) : Nat → Nat → Nat → Nat
  | _, 0, s => s
  | o, n + 1, s => absS A B (o + 1) n (s + (A[o]!.toInt.natAbs + B[o]!.toInt.natAbs))
def lim (A B : Array Int64) (o n : Nat) : Bool := decide (absS A B o n 0 ≤ 137438949376)

/-! ## The data of a node -/
/-- the waves of one frequency: coefficients of `m = 0, 1, ..` -/
structure Gr where
  a : Int
  b : Int
  c : List (Int × Int)
deriving Inhabited
def Gr.fl (g : Gr) : List WD := g.c.mapIdx fun m t => ⟨g.a, g.b, m, t.1, t.2⟩
def grpS (w : WD) (r : List Gr) : List Gr :=
  match r with
  | [] => [⟨w.a, w.b, [(w.C, w.D)]⟩]
  | g :: r => if w.a = g.a ∧ w.b = g.b then ⟨g.a, g.b, (w.C, w.D) :: g.c⟩ :: r else ⟨w.a, w.b, [(w.C, w.D)]⟩ :: g :: r
def group (l : List WD) : List Gr := l.foldr grpS []
/-- `exp (-i (arg (a + i b / √3) + π / 2))` in units `2^-80` -/
def unit80 (a b : Int) : Int × Int :=
  let N := (3 * a * a + b * b).toNat
  if N = 0 then (0, -1208925819614629174706176) else
  let x := (Nat.sqrt (3 * a.natAbs * a.natAbs * 1461501637330902918203684832716283019655932542976 / N) : Int)
  let y := (Nat.sqrt (b.natAbs * b.natAbs * 1461501637330902918203684832716283019655932542976 / N) : Int)
  let x := if a < 0 then -x else x; let y := if b < 0 then -y else y
  (-y, -x)
def cm (p q : Int × Int) : Int × Int := ((p.1 * q.1 - p.2 * q.2) / 1208925819614629174706176, (p.1 * q.2 + p.2 * q.1) / 1208925819614629174706176)
/-- `(C - i D) z^m`, units `2^-32` -/
def rot (z : Int × Int) : Int × Int → List (Int × Int) → List (Int64 × Int64)
  | _, [] => []
  | p, (C, D) :: l => (Int64.ofInt ((C * p.1 + D * p.2 + 151115727451828646838272) / 302231454903657293676544), Int64.ofInt ((C * p.2 - D * p.1 + 151115727451828646838272) / 302231454903657293676544)) :: rot z (cm p z) l
/-- the prepared frequencies with the same `|a|` -/
structure AG where
  n : Nat
  /-- `61` numbers for each frequency -/
  gr : Array Int64
  gi : Array Int64
  /-- `b + 83` after the change of sign -/
  bi : Array Nat
  /-- `a < 0`: conjugate -/
  fl : Array Bool
deriving Inhabited
structure ND where
  hs : Nat
  P0 : Int
  /-- all errors, units `2^-26 · 32` -/
  err : Nat
  ag : Array AG
def pad (l : List (Int64 × Int64)) : List (Int64 × Int64) := l ++ List.replicate (61 - l.length) (0, 0)
def mkAG (l : List Gr) : AG :=
  let r := l.flatMap fun g => pad (rot (unit80 g.a g.b) (1208925819614629174706176, 0) g.c)
  ⟨l.length, (r.map Prod.fst).toArray, (r.map Prod.snd).toArray, (l.map fun g => ((if g.a < 0 then -g.b else g.b) + 83).toNat).toArray, (l.map fun g => decide (g.a < 0)).toArray⟩
def Gr.ok (g : Gr) : Bool := decide ((g.a + g.b) % 2 = 0) && decide (g.a.natAbs ≤ 48) && decide (g.b.natAbs ≤ 83) && decide (g.c.length ≤ 61) && g.c.all fun t => decide (t.1.natAbs ≤ 1099511627776) && decide (t.2.natAbs ≤ 1099511627776)
/-- `|c| + |d|` -/
def nm (w : WD) : Nat := w.C.natAbs + w.D.natAbs
/-- bound of `|π a u / 256 + π b v / 512 + m w / 2^hs|` for `|u|, |v|, |w| ≤ 65/64`, unit `2^-20` -/
def wb (hs : Nat) (w : WD) : Nat := 13070 * w.a.natAbs + 6535 * w.b.natAbs + w.m * (2 ^ (20 - hs) + 2 ^ (14 - hs)) + 1
/-- the error of all steps, units `2^-21`: Taylor's formula, then rounding; `G` frequencies -/
def errN (hs G : Nat) (l : List WD) : Nat :=
  lsum (fun w => nm w * wb hs w ^ 8) l * 103 / (4032000 * 748288838313422294120286634350736906063837462003712) + lsum nm l * 1677 / 1073741824000 + G * 166 / 1000 + 78
def prep (hs : Nat) (P0 : Int) (l : List WD) : Option ND :=
  let gs := group l
  let ag := (Array.range 49).map fun a => mkAG (gs.filter fun g => g.a.natAbs = a)
  if decide (7 ≤ hs) && decide (hs ≤ 12) && decide (P0.natAbs ≤ 549755813888) && gs.all Gr.ok && decide (gs.flatMap Gr.fl = l)
    && ag.all (fun g => (List.range g.n).all fun p => lim g.gr g.gi (61 * p) 61) then some ⟨hs, P0, errN hs gs.length l, ag⟩ else none

/-! ## Three stages -/
/-- numbers `[k n + p]`, `k < 8`, `p < n` -/
structure A2 where
  n : Nat
  re : Array Int64
  im : Array Int64
deriving Inhabited
structure SL where
  nd : ND
  J : Nat
  v : Array A2
/-- the table over `m`: `[61 k + m]`; `s` a quarter turn -/
def tab3 (hs J s : Nat) (neg : Bool) : Array Int64 := Array.ofFn (n := 488) fun t =>
  let k := t.1 / 61; let m := t.1 % 61; let x := rn (cs (m * J + 32768 * (k + s)) * pw (th3 hs m) k); if neg then 0 - x else x
def slice (nd : ND) (J : Nat) : Option SL :=
  let C := tab3 nd.hs J 0 false; let S := tab3 nd.hs J 3 false; let S' := tab3 nd.hs J 3 true
  let v := nd.ag.map fun g =>
    (⟨g.n, Array.ofFn (n := 8 * g.n) fun t => rs 28 (dot2 g.gr g.gi C S' (61 * (t.1 % g.n)) (61 * (t.1 / g.n)) 61 0),
      Array.ofFn (n := 8 * g.n) fun t => let x := rs 28 (dot2 g.gr g.gi S C (61 * (t.1 % g.n)) (61 * (t.1 / g.n)) 61 0); if g.fl[t.1 % g.n]! then 0 - x else x⟩ : A2)
  if v.all fun g => (List.range 8).all fun k => lim g.re g.im (k * g.n) g.n then some ⟨nd, J, v⟩ else none

/-- the table over `b`: residue `r < 512` of `i₂`, `[(r 8 + j) 167 + b + 83]` -/
def tab2 (s : Nat) (neg : Bool) : Array Int64 := Array.ofFn (n := 684032) fun t =>
  let b : Int := (t.1 % 167 : Nat) - 83; let j := t.1 / 167 % 8; let r := t.1 / 1336
  let x := rn (cs (ang (b * (2 * r + 1) * 128) + 32768 * (j + s) + (if b < 0 then 65536 * j else 0)) * pw (th2 b.natAbs) j); if neg then 0 - x else x
def T2C := tab2 0 false
def T2S := tab2 3 false
def T2N := tab2 3 true
structure RW where
  nd : ND
  J : Nat
  i2 : Int
  /-- `[(8 k + j) 49 + a]` -/
  re : Array Int64
  im : Array Int64
def gath (T : Array Int64) (r : Nat) (n : Nat) (bi : Array Nat) : Array Int64 := Array.ofFn (n := 8 * n) fun t => T[(r * 8 + t.1 / n) * 167 + bi[t.1 % n]!]!
def row (sl : SL) (i2 : Int) : Option RW :=
  let r := (i2 % 512).toNat
  let R : Array (Array Int64 × Array Int64) := Array.ofFn (n := 49) fun a =>
    let g := sl.v[a.1]!; let bi := (sl.nd.ag[a.1]!).bi
    let C := gath T2C r g.n bi; let S := gath T2S r g.n bi; let N := gath T2N r g.n bi
    (Array.ofFn (n := 64) fun t => if t.1 / 8 + t.1 % 8 ≤ 7 then rs 30 (dot2 g.re g.im C N (t.1 / 8 * g.n) (t.1 % 8 * g.n) g.n 0) else 0,
     Array.ofFn (n := 64) fun t => if t.1 / 8 + t.1 % 8 ≤ 7 then rs 30 (dot2 g.re g.im S C (t.1 / 8 * g.n) (t.1 % 8 * g.n) g.n 0) else 0)
  let re := Array.ofFn (n := 3136) fun t => R[t.1 % 49]!.1[t.1 / 49]!
  let im := Array.ofFn (n := 3136) fun t => R[t.1 % 49]!.2[t.1 / 49]!
  if (List.range 64).all fun t => lim re im (49 * t) 49 then some ⟨sl.nd, sl.J, i2, re, im⟩ else none

/-- the table over `a`: residue `r < 256` of `i₁`, `[(r 8 + i) 49 + a]` -/
def tab1 (s : Nat) (neg : Bool) : Array Int64 := Array.ofFn (n := 100352) fun t =>
  let a := t.1 % 49; let i := t.1 / 49 % 8; let r := t.1 / 392
  let x := rn (cs (a * (2 * r + 1) * 256 + 32768 * (i + s)) * pw (th1 a) i); if neg then 0 - x else x
def T1C := tab1 0 false
def T1N := tab1 3 true
structure BP where
  hs : Nat
  P0 : Int64
  err : Int64
  /-- centers, units `2^-26` -/
  x0 : Int64
  y0 : Int64
  z0 : Int64
  /-- `[64 k + 8 j + i]`, unit `2^-28` -/
  c : Array Int64
/-- `π J / 2^16`, unit `2^-26` -/
def psi0 (J : Nat) : Int := (Pi60 * J + 562949953421312) / 1125899906842624
def base (rw : RW) (i1 : Int) : Option BP :=
  let r := (i1 % 256).toNat
  let c := Array.ofFn (n := 512) fun t =>
    let i := t.1 % 8; let jk := t.1 / 8
    if i + jk % 8 + jk / 8 ≤ 7 then rs 24 (dot2 rw.re rw.im T1C T1N (49 * jk) ((r * 8 + i) * 49) 49 0) else 0
  if i1.natAbs ≤ 1024 ∧ rw.i2.natAbs ≤ 1024 ∧ rw.J ≤ 131072 ∧ rw.nd.err ≤ 1048576 then
    some ⟨rw.nd.hs, Int64.ofInt rw.nd.P0, Int64.ofInt rw.nd.err, Int64.ofInt ((2 * i1 + 1) * 262144), Int64.ofInt ((2 * rw.i2 + 1) * 131072), Int64.ofInt (psi0 rw.J), c⟩
  else none
end Pp
end SigmaFifteen.FarR.Pair
