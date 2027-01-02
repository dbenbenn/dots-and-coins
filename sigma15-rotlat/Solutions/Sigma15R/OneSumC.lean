import Solutions.Sigma15R.OneCoreB
/-! # One far partner: check of a trigonometric polynomial against the bounds of the boxes (program, no Mathlib)

`P = 2^-20 (c0 + ∑ c · A m k)`, `A m k = C m (m + 2k) + C (m + k) (m - k) + C k (2m + k)`, `C m n = cos (π m x₁) cos (π n x₂)`.
Nodes `(X, Y)`, units `2^-16`. Column of `X`: `Q n = ∑ c cos (π m X)` over the waves with this `n`, unit `2^-26`; value at the node `∑ Q n cos (π n Y)`, unit `2^-52`, in machine integers:
the sum is right modulo `2^64`, and small. -/
set_option autoImplicit false
namespace SigmaFifteen.FarR.OneB.Sm

/-! ## Cosines: `cos (π j / 65536)`, unit `2^-26` -/
/-- `π 2^60` -/
def Pi60 : Nat := 3622009729038561421
/-- Taylor sum of the cosine, `y2 = y^2`, unit `2^-80` -/
def cosG (y2 : Int) : Nat → Nat → Int → Int → Int
  | 0, _, _, s => s
  | f + 1, i, t, s => let t := -(t * y2) / (1208925819614629174706176 * ((2 * i + 1) * (2 * i + 2) : Nat)); cosG y2 f (i + 1) t (s + t)
def cosV (j : Nat) : Int :=
  let y : Int := (Pi60 * j * 16 : Nat)
  (cosG (y * y / 1208925819614629174706176) 16 0 1208925819614629174706176 1208925819614629174706176 + 9007199254740992) / 18014398509481984
/-- a full period -/
def cosT : Array Int64 := let h := Array.ofFn (n := 65537) fun j => Int64.ofInt (cosV j.1); Array.ofFn (n := 131072) fun j => if j.1 ≤ 65536 then h[j.1]! else h[131072 - j.1]!
@[inline] def ct (j : Nat) : Int64 := cosT[j % 131072]!

/-! ## Polynomials -/
structure Orb where
  m : Nat
  k : Nat
  c : Int
structure Pol where
  c0 : Int
  os : List Orb
/-- the number of values of `n` -/
def KN : Nat := 192
def Orb.ok (o : Orb) : Bool := decide (o.k ≤ o.m) && decide (2 * o.m + o.k < KN)
def Orb.N (o : Orb) : Nat := 4 * (o.m * o.m + o.m * o.k + o.k * o.k)
def lsum {α : Type} (f : α → Nat) (l : List α) : Nat := l.foldr (fun o s => f o + s) 0
/-- all errors in the unit `2^-52`: second order between nodes of spacing `2h`, `h`; cosines; rounding of the columns -/
def errE (P : Pol) (h : Nat) : Int :=
  ((4318 * (h * h) * lsum (fun o => o.c.natAbs * o.N) P.os) / 1000 + 1 + 576 * lsum (fun o => o.c.natAbs) P.os + KN * 67108865 : Nat)

def upd (X : Nat) (Q : Array Int) (o : Orb) : Array Int :=
  let Q := Q.modify (o.m + 2 * o.k) (· + o.c * (ct (o.m * X)).toInt)
  let Q := Q.modify (o.m - o.k) (· + o.c * (ct ((o.m + o.k) * X)).toInt)
  Q.modify (2 * o.m + o.k) (· + o.c * (ct (o.k * X)).toInt)
/-- the column, unit `2^-46` -/
def colZ (P : Pol) (X : Nat) : Array Int := P.os.foldl (upd X) (Array.replicate KN 0)
def rd (q : Int) : Int := q / 1048576
/-- the column, unit `2^-26` -/
def col (P : Pol) (X : Nat) : Option (Array Int64) :=
  let Q := colZ P X
  if lsum (fun n => (rd Q[n]!).natAbs) (List.range KN) < 34359738368 then some (Q.map fun q => Int64.ofInt (rd q)) else none
/-- `a + ∑ Q n c (n Y)` -/
@[specialize] def dotF (c : Nat → Int64) (Q : Array Int64) (Y : Nat) : Nat → Int64 → Int64
  | 0, a => a
  | n + 1, a => dotF c Q Y n (a + Q[n]! * c (n * Y))
def dotG (Q : Array Int64) (Y : Nat) : Int64 := dotF (fun j => ct j) Q Y KN 0
/-- the value at the node, unit `2^-52` -/
def val (P : Pol) (Q : Array Int64) (Y : Nat) : Int := (dotG Q Y).toInt + P.c0 * 4294967296

/-! ## Nodes -/
/-- `(x1 - x0) (y1 - y0)` times the bilinear interpolation of the corner values -/
def bilZ (b : Bx) (r : R4) (X Y : Int) : Int :=
  let u := X - b.x0.z; let u' := b.x1.z - X
  (b.y1.z - Y) * (u' * r.va.z + u * r.vb.z) + (Y - b.y0.z) * (u' * r.vc.z + u * r.vd.z)
/-- `κ bil / D + errors ≤ P` at a node; `M = 10^6 D (x1 - x0) (y1 - y0)`, `V` the value less the errors -/
def nodeOK (b : Bx) (r : R4) (M : Int) (X Y : Nat) (V : Int) : Bool :=
  let w := bilZ b r X Y
  decide ((17320508075 * w + w.natAbs) * 4503599627370496 ≤ V * M)
def bigM (b : Bx) (D : Nat) : Int := 1000000 * D * ((b.x1.z - b.x0.z) * (b.y1.z - b.y0.z))

def mkBx (x0 x1 y0 y1 : Nat) : Option Bx := do
  let x0 ← I64.ofI? 65536 (by decide) x0
  let x1 ← I64.ofI? 65536 (by decide) x1
  let y0 ← I64.ofI? 32768 (by decide) y0
  let y1 ← I64.ofI? 32768 (by decide) y1
  return ⟨x0, x1, y0, y1⟩
/-- `n` columns at `X0 + i d` -/
def cols (P : Pol) (X0 d : Nat) (n : Nat) : Array (Option (Array Int64)) := Array.ofFn (n := n) fun i => col P (X0 + i.1 * d)

/-- one box: all nodes -/
def boxOKc (cv : Bx → Option R4) (P : Pol) (D : Nat) (E : Int) (h s : Nat) (Q : Array (Option (Array Int64))) (a b : Nat) : Bool :=
  match mkBx (2 * (h * s) * a) (2 * (h * s) * (a + 1)) (h * s * b) (h * s * (b + 1)) with
  | none => false
  | some bx => match cv bx with
    | none => false
    | some r => let M := bigM bx D
      (List.range (s + 1)).all fun i => match Q[i]?.join with
        | none => false
        | some q => (List.range (s + 1)).all fun j => let Y := h * s * b + h * j; nodeOK bx r M (2 * (h * s) * a + i * (2 * h)) Y (val P q Y - E)
/-- the boxes `[a, a + 1] × [b, b + 1] / 2`, unit `2 h s`, `b ≤ 2 (a + 1) / 3`; nodes of spacing `2h`, `h` -/
def slab (cv : Bx → Option R4) (P : Pol) (D h s a : Nat) : Bool :=
  let E := errE P h; let Q := cols P (2 * (h * s) * a) (2 * h) (s + 1)
  (List.range (2 * (a + 1) / 3 + 1)).all fun b => boxOKc cv P D E h s Q a b

/-- `f i` for `i < n`, in tasks -/
def pall (n : Nat) (f : Nat → Bool) : Bool := ((List.range n).map fun i => Task.spawn fun _ => f i).all Task.get
/-- the slabs `a0 ≤ a < a0 + n` -/
def slabs (cv : Bx → Option R4) (P : Pol) (D h s a0 n : Nat) : Bool := pall n fun i => slab cv P D h s (a0 + i)

/-! ## Cones: the ring `i`, `x₁ ∈ [128 i, 128 (i + 1)]`; nodes of spacing 4, 2 -/
/-- the cell `(p, q)` of the ring against the cone `k` -/
def coneCell (P : Pol) (E M : Int) (bx : Bx) (r : R4) (Q : Array (Option (Array Int64))) (i k p q : Nat) : Bool :=
  let X := 128 * i + 4 * p; let Y := 2 * q
  if k * X ≤ 768 * (Y + 2) ∧ 768 * Y ≤ (k + 1) * (X + 4) then
    match Q[p]?.join, Q[p + 1]?.join with
    | some q0, some q1 => nodeOK bx r M X Y (val P q0 Y - E) && nodeOK bx r M X (Y + 2) (val P q0 (Y + 2) - E)
      && nodeOK bx r M (X + 4) Y (val P q1 Y - E) && nodeOK bx r M (X + 4) (Y + 2) (val P q1 (Y + 2) - E)
    | _, _ => false
  else true
def cone (cc : Bx → Nat → Option R4) (P : Pol) (D : Nat) (E : Int) (Q : Array (Option (Array Int64))) (i k : Nat) : Bool :=
  match mkBx (128 * i) (128 * (i + 1)) 0 ((128 * (i + 1) + 2) / 3) with
  | none => false
  | some bx => match cc bx k with
    | none => false
    | some r => let M := bigM bx D; (List.range 32).all fun p => (List.range 86).all fun q => coneCell P E M bx r Q i k p q
def ring (cc : Bx → Nat → Option R4) (P : Pol) (D i : Nat) : Bool :=
  let E := errE P 2; let Q := cols P (128 * i) 4 33; pall 256 fun k => cone cc P D E Q i k

/-! ## The programs of the bounds (as in `OneIf`) -/
def pS : Par := ⟨0.0003, 0.01, 3, 10⟩
def conG (iv : I64 1024 → I64 1024 → Nd → Nat → I64 5120 → I64 5120 → I64 5120 → I64 5120 → Bx → UInt8 → Option Res) (T : Array (Option Nd)) (b : Bx) (k : Nat) : Option R4 :=
  match I64.ofI? 1024 (by decide) (k : Int), I64.ofI? 1024 (by decide) ((k + 1 : Nat) : Int) with
  | some k0, some k1 => boxG (iv k0 k1) T b
  | _, _ => none
def cS : Bx → Option R4 := boxS pS mkTab
def kS : Bx → Nat → Option R4 := conG (coneS pS) mkTab
def cB : Bx → Option R4 := boxB pS mkTab
def kB' : Bx → Nat → Option R4 := conG (coneB pS) mkTab
def DS : Nat := 156 * 2 ^ 54
def DB : Nat := 12 * 2 ^ 58

/-! ## The series -/
/-- the terms of the mean, unit `2^-32` -/
def serL (os : List Orb) : List (Nat × Int) := os.map fun o => (o.N, o.c * 12288)
/-- neighbors with the same `N` are added -/
def grp : List (Nat × Int) → List (Nat × Int)
  | [] => []
  | (N, c) :: l => match grp l with
    | (N', c') :: l' => if N = N' then (N, c + c') :: l' else (N, c) :: (N', c') :: l'
    | [] => [(N, c)]

/-- integers, 7 characters each -/
def decZ (s : String) : Array Int :=
  let b := s.toUTF8
  Array.ofFn (n := b.size / 7) fun i => let d := fun k => (b.get! (7 * i.1 + k)).toNat - 36
    Int.ofNat (d 0 + 56 * (d 1 + 56 * (d 2 + 56 * (d 3 + 56 * (d 4 + 56 * (d 5 + 56 * d 6)))))) - 863547424768
def decL (s : String) : List (Nat × Int) := let a := decZ s; (List.range (a.size / 2)).map fun i => (a[2 * i]!.toNat, a[2 * i + 1]!)
/-- orbits: `(256 m + k, c)` -/
def decO (s : String) : List Orb := (decL s).map fun t => ⟨t.1 / 256, t.1 % 256, t.2⟩
end SigmaFifteen.FarR.OneB.Sm
