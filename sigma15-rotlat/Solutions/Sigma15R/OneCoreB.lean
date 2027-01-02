import Solutions.Sigma15R.OneCore
/-! # The function of the products `N N'` on a box (program, no Mathlib)

For one partner `c` with `(v, c) > 0`: `N = 1` only if `s < |c|² / (2 (v, c))`, and this quotient is convex in the box and in the direction. -/
set_option autoImplicit false
namespace SigmaFifteen.FarR.OneB
open I64

/-- `q ≥ |c|² / (2 (v, c))`, units `2^-20`, tested -/
@[inline] def qq (N : I64 77309411328) (a : I64 1610612736) : Option (I64 2097152) :=
  let N' := mul N (c 16384 16384)
  let q := cut 2097152 (N'.v / a.v + 1) (-2097152) 2097152
  if le (c 1 1) a && le (c 0 0) q && le N' (mul q a) then some q else none

@[inline] def bpos (s : I64 4398046511104) (b : I64 2199023255552) : I64 1610612737 := if le b s then up12 (sub s b) 1610612737 else c 0 _
/-- `∑ Δk (s - b)⁺`, units `2^-28` -/
@[inline] def yB (s : I64 4398046511104) (b0 b1 b2 : I64 2199023255552) : I64 38364795395340 :=
  wk (add (add (mul (c 172 172) (bpos s b0)) (mul (c 1561 1561) (bpos s b1))) (mul (c 22087 22087) (bpos s b2))) _
@[inline] def sq (q : I64 2097152) : I64 4398046511104 := wk (mul q q) _
@[inline] def trB (n : Nd) (x y : I64 38364795395340) : I64 1152921504606846976 := wk (mul (add x y) n.pw) _

/-- the bound by the partner at one corner -/
def cornB (n : Nd) (V1 V2 U1 U2 : I64 5120) (x : I64 196608) (y : I64 98304) : Option (I64 1152921504606846976) :=
  match qq (wk (nV x y) _) (wk (aV V1 V2 x y) _) with
  | none => none
  | some q => match qq (wk (nV x y) _) (wk (aV U1 U2 x y) _) with
    | none => none
    | some q' => some (trB n (yB (sq q) n.b00 n.b10 n.b20) (yB (sq q') n.b01 n.b11 n.b21))
/-- the bound by the partner at `(x, y)` -/
def valB (n : Nd) (V1 V2 U1 U2 : I64 5120) (x0 x1 : I64 196608) (y0 y1 : I64 98304) : Option R4 :=
  match cornB n V1 V2 U1 U2 x0 y0, cornB n V1 V2 U1 U2 x1 y0, cornB n V1 V2 U1 U2 x0 y1, cornB n V1 V2 U1 U2 x1 y1 with
  | some a, some b, some c, some d => some ⟨a, b, c, d⟩
  | _, _, _, _ => none

/-- hints: best partner, its value at the center, mask of partners near the band, smallest `σ` at the middle -/
structure Hb where
  j : Nat
  v : Float
  ms : UInt8
  sm : Float
@[noinline] def kb0 : Float := 172
@[noinline] def kb1 : Float := 1561
@[noinline] def kb2 : Float := 22087
@[noinline] def u40 : Float := 9.094947017729282e-13
@[noinline] def h106 : Float := 1.06
/-- `2 * 0.75 * 22087 / 3072²` -/
@[noinline] def hcu : Float := 0.0035106
@[noinline] def SCB : Float := 17320.508 / 12 * 3.469446951953614e-18 * 268435456
@[inline] def fpos (x : Float) : Float := if x > 0 then x else 0
@[inline] def yF (s : Float) (b0 b1 b2 : I64 2199023255552) : Float := kb0 * fpos (s - b0.fl * u40) + kb1 * fpos (s - b1.fl * u40) + kb2 * fpos (s - b2.fl * u40)
def hintB (n : Nd) (V1 V2 U1 U2 : I64 5120) (b : Bx) (mask : UInt8) : Nat → Hb → Hb
  | 0, h => h
  | j + 1, h =>
    let bit := (1 : UInt8) <<< (UInt8.ofNat j)
    if mask &&& bit = 0 then hintB n V1 V2 U1 U2 b mask j h else
    let ox := offX j; let oy := offY j
    let px := ((add b.x0 ox).fl + (add b.x1 ox).fl) * h0; let py := ((add b.y0 oy).fl + (add b.y1 oy).fl) * h0; let N := px * px + 3 * py * py
    let a0 := (V1.fl * px + V2.fl * py) / 1024; let a1 := (U1.fl * px + U2.fl * py) / 1024
    if N > h106 * a0 && N > h106 * a1 then hintB n V1 V2 U1 U2 b mask j h else
    let am := (a0 + a1) * h2; let sm := if am > 0 then (N / am) * (N / am) else 9; let sm := if h.sm < sm then h.sm else sm
    let h := { h with ms := h.ms ||| bit, sm := sm }
    if a0 > h9 * N && a1 > h9 * N then
      let v := yF ((N / a0) * (N / a0)) n.b00 n.b10 n.b20 + yF ((N / a1) * (N / a1)) n.b01 n.b11 n.b21
      hintB n V1 V2 U1 U2 b mask j (if v < h.v then { h with j := j, v := v } else h)
    else hintB n V1 V2 U1 U2 b mask j h

def ivalB (P : Par) (n : Nd) (lev : Nat) (V1 V2 U1 U2 : I64 5120) (b : Bx) (mask : UInt8) : Option Res :=
  let fu : R4 := let v := trB n (yB (wk n.f0 _) n.b00 n.b10 n.b20) (yB (wk n.f1 _) n.b01 n.b11 n.b21); ⟨v, v, v, v⟩
  let fv := yF (n.f0.fl * u40) n.b00 n.b10 n.b20 + yF (n.f1.fl * u40) n.b01 n.b11 n.b21
  let h := hintB n V1 V2 U1 U2 b mask 7 ⟨7, fv, 0, 2⟩
  let mb := fun (x y : I64 2199023255552) => (x.fl + y.fl) * h2 * u40
  let sm := let e := (n.f0.fl + n.f1.fl) * h2 * u40; if h.sm < e then h.sm else e
  let mi := 2 * (kb0 * fpos (sm - mb n.b00 n.b01) + kb1 * fpos (sm - mb n.b10 n.b11) + kb2 * fpos (sm - mb n.b20 n.b21))
  if P.lmax ≤ lev || P.lmin ≤ lev && (h.v - mi + (if h.v > 0 then hcu * n.pw.fl * n.pw.fl else 0)) * n.pw.fl * SCB ≤ P.tol then
    if h.j < 7 then
      match valB n V1 V2 U1 U2 (add b.x0 (offX h.j)) (add b.x1 (offX h.j)) (add b.y0 (offY h.j)) (add b.y1 (offY h.j)) with
      | some r => if le (mx4 r.va r.vb r.vc r.vd) fu.va then some (.val r) else if P.lmax ≤ lev then some (.val fu) else some (.split h.ms)
      | none => if P.lmax ≤ lev then some (.val fu) else some (.split h.ms)
    else some (.val fu)
  else some (.split h.ms)

def boxB (P : Par) (T : Array (Option Nd)) (b : Bx) : Option R4 := boxG (ivalB P) T b
def coneB (P : Par) (k0 k1 : I64 1024) (n : Nd) (lev : Nat) (V1 V2 U1 U2 : I64 5120) (b : Bx) (m : UInt8) : Option Res :=
  if m &&& 1 = 0 then ivalB P n lev V1 V2 U1 U2 b m else
  match coneT n k0 k1 V1 V2 U1 U2 b with
  | 0 => some (.val .zero)
  | 1 => ivalB P n lev V1 V2 U1 U2 b (m &&& 254)
  | _ => match ivalB P n lev V1 V2 U1 U2 b (m &&& 254) with
    | some (.split m) => some (.split (m ||| 1))
    | x => x
end SigmaFifteen.FarR.OneB
