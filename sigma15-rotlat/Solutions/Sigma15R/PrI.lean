import Solutions.Sigma15R.PrF
/-! # Pairs: upper bound of the pair term over one half sector on a cell (program, no Mathlib)

The planner chooses pieces of the direction `u` in `[0, 1]` with floating point hints. A state carries an (erased) proof of the invariant `P pos R`; the only ways to
move it are the rules of `Rules`, whose conditions are checked with integers. So nothing has to be proved about the planner. Rules: `PrJ.lean`. -/
set_option autoImplicit false
namespace SigmaFifteen.FarR.Pair
open SigmaFifteen.FarR.OneB (I64)
open SigmaFifteen.FarR.OneB.I64
open TM

/-! ### Numbers -/
/-! constants (a literal inside a function is converted at every call) -/
def k0p002 : Float := 0.002
def k0p01 : Float := 0.01
def k0p015625 : Float := 0.015625
def k0p02 : Float := 0.02
def k0p027777777777777776 : Float := 0.027777777777777776
def k0p05 : Float := 0.05
def k0p125 : Float := 0.125
def k0p3333333333333333 : Float := 0.3333333333333333
def k0p4 : Float := 0.4
def k0p5 : Float := 0.5
def k0p6 : Float := 0.6
def k50 : Float := 50
def k1em12 : Float := 1e-12
def k1em3 : Float := 1e-3
def k1em4 : Float := 1e-4
def k1em6 : Float := 1e-6
def k1em7 : Float := 1e-7
def k1p0 : Float := 1.0
def k1p0277777777777777 : Float := 1.0277777777777777
def k1p03 : Float := 1.03
def k1p05 : Float := 1.05
def k1p0555555555555556 : Float := 1.0555555555555556
def k1p0833333333333333 : Float := 1.0833333333333333
def k1p1 : Float := 1.1
def k1p3 : Float := 1.3
def k1p7 : Float := 1.7
def k3em8 : Float := 3e-8
def k9p5367431640625em7 : Float := 9.5367431640625e-7

abbrev Pos := I64 SS
def fS : Float := 67108864.0
def fi : Float := 1.4901161193847656e-8
@[inline] def toF {n : Nat} (x : I64 n) : Float := x.v.toFloat * fi
@[inline] def TM.hf (a : TM) : Float := toF a.hi
@[inline] def TM.lf (a : TM) : Float := toF a.lo
@[inline] def TM.Lf (a : TM) : Float := toF a.L
/-- a word cut to `[-2^30, 2^30]` -/
@[inline] def cl30 (x : Int64) : I64 BB := if h : fit x = true then ⟨x, fit_h h⟩ else if x < 0 then ⟨-1073741824, by decide⟩ else ⟨1073741824, by decide⟩
@[inline] def ofF (x : Float) : I64 BB := cl30 (x * fS).toInt64
/-- a direction: cut to `[0, 1]` -/
@[inline] def ps (x : Int64) : Pos := if h : 0 ≤ x ∧ x ≤ 67108864 then ⟨x, by
  have h1 := Int64.le_iff_toInt_le.1 h.1; have h2 := Int64.le_iff_toInt_le.1 h.2
  have e1 : (67108864 : Int64).toInt = 67108864 := by decide
  have e2 : (0 : Int64).toInt = 0 := rfl
  rw [e2] at h1; rw [e1] at h2; unfold SS; omega⟩ else if x < 0 then ⟨0, by decide⟩ else ⟨67108864, by decide⟩
@[inline] def fpos (x : Float) : Pos := ps (x * fS).toInt64
abbrev p0 : Pos := ⟨0, by decide⟩
abbrev p1 : Pos := ⟨67108864, by decide⟩
@[inline] def pB (p : Pos) : I64 BB := p.wk BB
/-- `3 S² + u²` -/
@[inline] def w3 (u : Pos) : I64 18014398509481984 := (⟨13510798882111488, by decide⟩ : I64 13510798882111488).add (u.mul u)
/-- upper bound of `ρ(u)` -/
@[inline] def rhoU (u : Pos) : I64 134217728 :=
  let r := (Float.sqrt ((w3 u).v.toFloat * k0p3333333333333333)).toInt64 + 1
  if h : 0 ≤ r ∧ r ≤ 134217728 then
    let R : I64 134217728 := ⟨r, by
      have h1 := Int64.le_iff_toInt_le.1 h.1; have h2 := Int64.le_iff_toInt_le.1 h.2
      have e1 : (134217728 : Int64).toInt = 134217728 := by decide
      have e2 : (0 : Int64).toInt = 0 := rfl
      rw [e2] at h1; rw [e1] at h2; omega⟩
    if (w3 u).v ≤ ((R.mul R).mul (⟨3, by decide⟩ : I64 3)).v then R else ⟨134217728, by decide⟩
  else ⟨134217728, by decide⟩

/-! ### Discs of a chart -/
structure Act where
  N : TM
  a : TM
  b : TM
  cut : Bool
  pt : Nat
  /-- part of the direction that is cut at the center; hints -/
  lo : Float
  hi : Float
  Nf : Float
  af : Float
  bf : Float
instance : Inhabited Act := ⟨⟨TM.bad, TM.bad, TM.bad, false, 0, -2, -2, 9, 0, 0⟩⟩

/-- the disc cuts at `u`: `ρ N - a - u b < 0` -/
def badAt (d : Act) (u : Pos) : Bool :=
  let F := ((TM.mulk 26 d.N ((rhoU u).wk 2147483648)).sub d.a).sub (TM.mulk 26 d.b (u.wk 2147483648))
  F.ok && decide (F.hi.v < 0)
/-- hint: the upper bound of `ρ N - a - u b` -/
def badF (d : Act) (u : Pos) : Float :=
  let F := ((TM.mulk 26 d.N ((rhoU u).wk 2147483648)).sub d.a).sub (TM.mulk 26 d.b (u.wk 2147483648))
  if F.ok then F.hf else 1
/-- `K1 + K2 u ≤ ρ(u)` for all `u` -/
@[inline] def lineOK (K1 K2 : Pos) : Bool := decide (((K1.mul K1).add ((K2.mul K2).mul (⟨3, by decide⟩ : I64 3))).v ≤ 4503599627370496)
structure Side where
  ok : Bool
  /-- hint: a larger shift that may help -/
  sh : Float
/-- the disc is good at all `u ≥ T` (`r = true`) or `u ≤ T` -/
def side (d : Act) (T : TM) (r : Bool) : Side :=
  let v := let c := toF T.c; if c < 0 then 0 else if c > 1 then 1 else c
  let i := 1 / Float.sqrt (1 + v * v / 3)
  let K1 := ps ((i * fS).toInt64 - 1)
  let K2 := ps (i * v * fS / 3).toInt64
  let s := (TM.mulk 26 d.N (K2.wk 2147483648)).sub d.b
  let f := ((TM.mulk 26 d.N (K1.wk 2147483648)).sub d.a).add (s.mul T)
  let e := lineOK K1 K2
  let so := if r then decide (0 ≤ s.lo.v) else decide (s.hi.v ≤ 0)
  let fo := decide (0 ≤ f.lo.v)
  let g := Float.abs (toF s.c)
  ⟨e && s.ok && f.ok && so && fo, if so && s.ok && f.ok then (if fo then k1em7 else -f.lf / (if g < k0p02 then k0p02 else g)) else k0p01⟩

/-! ### Lines above the clipped sums -/
abbrev Wt := I64 262144
/-- three weights, units `2^-20` -/
structure W3 where
  a : Wt
  b : Wt
  c : Wt
def wAi : W3 := ⟨⟨68251, by decide⟩, ⟨65861, by decide⟩, ⟨52531, by decide⟩⟩
def wBi : W3 := ⟨⟨81693, by decide⟩, ⟨84926, by decide⟩, ⟨100668, by decide⟩⟩
def wKi : W3 := ⟨⟨-149772, by decide⟩, ⟨-149054, by decide⟩, ⟨-129379, by decide⟩⟩
def wKA : W3 := ⟨⟨-81521, by decide⟩, ⟨-83193, by decide⟩, ⟨-76848, by decide⟩⟩
def wKB : W3 := ⟨⟨-68079, by decide⟩, ⟨-64128, by decide⟩, ⟨-28711, by decide⟩⟩
def wKAB : W3 := ⟨⟨172, by decide⟩, ⟨1733, by decide⟩, ⟨23820, by decide⟩⟩
/-- `36 G`, units `2^-26` -/
abbrev G36 := I64 8589934592
@[inline] def clS {n : Nat} (x : I64 n) : I64 SS := if h : 0 ≤ x.v ∧ x.v ≤ 67108864 then ⟨x.v, by
  have h1 := Int64.le_iff_toInt_le.1 h.1; have h2 := Int64.le_iff_toInt_le.1 h.2
  have e1 : (67108864 : Int64).toInt = 67108864 := by decide
  have e2 : (0 : Int64).toInt = 0 := rfl
  rw [e2] at h1; rw [e1] at h2; unfold SS; omega⟩ else if x.v < 0 then ⟨0, by decide⟩ else ⟨67108864, by decide⟩
abbrev B0 : G36 := ⟨2415919104, by decide⟩
abbrev B1 : G36 := ⟨2483027968, by decide⟩
abbrev B2 : G36 := ⟨2550136832, by decide⟩
abbrev B3 : G36 := ⟨2617245696, by decide⟩
/-- `Φ(G) - s G`, units `2^-46 / 36` -/
@[inline] def phS (w : W3) (s : Wt) (G : G36) : I64 2304576371818496 :=
  (((w.a.mul (clS (G.sub B0))).add (w.b.mul (clS (G.sub B1)))).add (w.c.mul (clS (G.sub B2)))).sub (s.mul G)
@[inline] def mxIf (c : Bool) (x y : I64 2304576371818496) : I64 2304576371818496 := if c then mx x y else x
/-- largest value on `[lo, hi]` -/
@[inline] def phM (w : W3) (s : Wt) (lo hi : G36) : I64 2304576371818496 :=
  let f := phS w s
  let m := mx (f lo) (f hi)
  if hi.v ≤ B0.v || B3.v ≤ lo.v then m else
    mxIf (lt lo B0 && lt B0 hi) (mxIf (lt lo B1 && lt B1 hi) (mxIf (lt lo B2 && lt B2 hi) (mxIf (lt lo B3 && lt B3 hi) m (f B3)) (f B2)) (f B1)) (f B0)
structure Ln where
  s : Wt
  /-- units `2^-26` -/
  k : I64 1073741824
@[inline] def wtF (x : Float) : Wt := let v := x.toInt64; if h : -262144 ≤ v ∧ v ≤ 262144 then ⟨v, by
  have h1 := Int64.le_iff_toInt_le.1 h.1; have h2 := Int64.le_iff_toInt_le.1 h.2
  have e1 : (262144 : Int64).toInt = 262144 := by decide
  have e2 : (-262144 : Int64).toInt = -262144 := by decide
  rw [e2] at h1; rw [e1] at h2; omega⟩ else ⟨0, by decide⟩
/-- from units `2^-46 / 36` to `2^-26`, rounded up -/
@[inline] def dn36 (x : I64 2304576371818496) : I64 1073741824 :=
  let q := x.v / 37748736 + 1
  if h : fit q = true then ⟨q, fit_h h⟩ else ⟨1073741824, by decide⟩
def pwt (w : W3) (at_ : Float) : Wt := if at_ < 1 then ⟨0, by decide⟩ else if at_ < k1p0277777777777777 then w.a else if at_ < k1p0555555555555556 then w.b else if at_ < k1p0833333333333333 then w.c else ⟨0, by decide⟩
/-- a line above `Φ` on `[lo, hi]` with a small value at `at_`; `pos`: slope at least 0 -/
def lineOf (w : W3) (pos : Bool) (lo hi : G36) (at_ : Float) : Ln :=
  let fix (s : Wt) : Wt := if pos && decide (s.v < 0) then ⟨0, by decide⟩ else s
  let mk (s : Wt) : Ln := ⟨s, dn36 (phM w s lo hi)⟩
  let s1 := fix (pwt w at_)
  let l1 := mk s1
  let z : Wt := ⟨0, by decide⟩
  if (hi.v ≤ B0.v || B3.v ≤ lo.v || (B0.v ≤ lo.v && hi.v ≤ B1.v) || (B1.v ≤ lo.v && hi.v ≤ B2.v) || (B2.v ≤ lo.v && hi.v ≤ B3.v)) && s1.v == (pwt w at_).v then l1 else
    let s2 := fix (wtF ((((phS w z hi).v - (phS w z lo).v).toFloat) / ((hi.v - lo.v).toFloat + 1)))
    let l2 := mk s2
    let val (l : Ln) : Float := l.s.v.toFloat * 64 * at_ + l.k.v.toFloat
    if val l2 < val l1 then l2 else l1

/-! ### A chord above `V` -/
/-- `w(u)` rounded down: `z ≤ S w < z + 1` -/
@[inline] def wF (u : Pos) : I64 134217728 := let q := dv (w3 u) (⟨201326592, by decide⟩ : I64 201326592) (by decide)
  if h : 0 ≤ q.v ∧ q.v ≤ 134217728 then ⟨q.v, by
    have h1 := Int64.le_iff_toInt_le.1 h.1; have h2 := Int64.le_iff_toInt_le.1 h.2
    have e1 : (134217728 : Int64).toInt = 134217728 := by decide
    have e2 : (0 : Int64).toInt = 0 := rfl
    rw [e2] at h1; rw [e1] at h2; omega⟩ else ⟨67108864, by decide⟩
/-- above `K / w` -/
@[inline] def kw (K : I64 4294967296) (W : I64 134217728) : I64 4294967298 :=
  if h : 0 ≤ K.v ∧ (1 : Int64) ≤ W.v then
    ((shr 26 (K.mul (clS (I64.add (dv (⟨4503599627370496, by decide⟩ : I64 4503599627370496) W h.2) (⟨1, by decide⟩ : I64 1))))).add (⟨1, by decide⟩ : I64 1)).wk _
  else
    let W1 := W.add (⟨1, by decide⟩ : I64 1)
    if h : (1 : Int64) ≤ W1.v then ((shr 26 (K.mul (clS (dv (⟨4503599627370496, by decide⟩ : I64 4503599627370496) W1 h)))).add (⟨1, by decide⟩ : I64 1)).wk _ else ⟨4294967296, by decide⟩
/-- the square of the length at which a disc is reached, at `u` -/
def satV (d : Act) (u : Pos) : TM := (TM.div d.N (d.a.add (TM.mulk 26 d.b (u.wk 2147483648)))).sqr
structure Chd where
  ok : Bool
  L0 : TM
  L1 : TM
/-- range of `36 min(S,1) w` -/
@[inline] def gLo (a b : TM) (Wp : I64 134217728) : G36 := let s := clS (mn a.lo b.lo); let g := shr 26 (s.mul Wp); ⟨(g.mul (⟨36, by decide⟩ : I64 36)).v, Nat.le_trans (g.mul (⟨36, by decide⟩ : I64 36)).h (by decide)⟩
@[inline] def gHi (a b : TM) (Wq : I64 134217728) : G36 := let s := clS (mx a.hi b.hi)
  let g := (shr 26 (s.mul (Wq.add (⟨1, by decide⟩ : I64 1)))).add (⟨1, by decide⟩ : I64 1); ⟨(g.mul (⟨36, by decide⟩ : I64 36)).v, Nat.le_trans (g.mul (⟨36, by decide⟩ : I64 36)).h (by decide)⟩
@[inline] def gW0 (W : I64 134217728) : G36 := (W.mul (⟨36, by decide⟩ : I64 36)).wk _
@[inline] def gW1 (W : I64 134217728) : G36 := ((W.add (⟨1, by decide⟩ : I64 1)).mul (⟨36, by decide⟩ : I64 36)).wk _
def phF (w : W3) (g : Float) : Float :=
  let c := fun (b : Float) => let x := g - b; if x < 0 then 0 else if x > k0p027777777777777776 then k0p027777777777777776 else x
  w.a.v.toFloat * c 1 + w.b.v.toFloat * c k1p0277777777777777 + w.c.v.toFloat * c k1p0555555555555556
/-- the chord with the lines `lw` (terms in `w`), `lx`, `ly` -/
@[inline] def chdV (p q : Pos) (Wp Wq : I64 134217728) (lw lx ly : Ln) (x0 x1 y0 y1 : TM) : Chd :=
  let K : I64 4294967296 := ((lw.k.add lx.k).add ly.k).wk _
  let h := clS (q.sub p)
  let cv : I64 BB := if 0 < K.v then cl30 ((((shr 26 ((shr 26 (K.mul h)).add (⟨1, by decide⟩ : I64 1) |>.mul h)).add (⟨1, by decide⟩ : I64 1)).v) / 12 + 1) else ⟨0, by decide⟩
  let s0 := lw.s.mul (⟨64, by decide⟩ : I64 64)
  let e0 := (s0.add (kw K Wp)).add cv
  let e1 := (s0.add (kw K Wq)).add cv
  let c0 := cl30 e0.v
  let c1 := cl30 e1.v
  let t := fun (l : Ln) (s : TM) (r : TM) => if l.s.v == 0 then r else r.add (TM.mulk 20 s (l.s.wk 2147483648))
  ⟨c0.v == e0.v && c1.v == e1.v && 0 ≤ lx.s.v && 0 ≤ ly.s.v, t ly y0 (t lx x0 (TM.cst c0)), t ly y1 (t lx x1 (TM.cst c1))⟩
/-- `x`, `y`: values of `satV` at both ends for a disc of the partner; `ux`, `uy`: whether they are used -/
def chord (p q : Pos) (ux : Bool) (x0 x1 : TM) (uy : Bool) (y0 y1 : TM) : Chd :=
  let Wp := wF p; let Wq := wF q
  let wm := (toF Wp + toF Wq) * k0p5
  let xm := if ux then (toF x0.c + toF x1.c) * k0p5 * wm else 99
  let ym := if uy then (toF y0.c + toF y1.c) * k0p5 * wm else 99
  let sw := decide (ym ≤ xm)
  let wx := if sw then wAi else wBi
  let wy := if sw then wBi else wAi
  let z : Ln := ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩
  let lx := if ux then lineOf wx true (gLo x0 x1 Wp) (gHi x0 x1 Wq) xm else z
  let ly := if uy then lineOf wy true (gLo y0 y1 Wp) (gHi y0 y1 Wq) ym else z
  let ux := ux && decide (lx.s.v.toFloat * xm + lx.k.v.toFloat * k0p015625 ≤ phF wx wm)
  let uy := uy && decide (ly.s.v.toFloat * ym + ly.k.v.toFloat * k0p015625 ≤ phF wy wm)
  let lx := if ux then lx else z
  let ly := if uy then ly else z
  let ww := if ux then (if uy then wKi else if sw then wKB else wKA) else if uy then (if sw then wKA else wKB) else wKAB
  let lw := lineOf ww false (gW0 Wp) (gW1 Wq) wm
  let r := chdV p q Wp Wq lw lx ly x0 x1 y0 y1
  ⟨r.ok && (!ux || (x0.ok && x1.ok)) && (!uy || (y0.ok && y1.ok)), r.L0, r.L1⟩

/-! ### New values -/
@[inline] def pos0 (x : I64 6442450944) : I64 6442450944 := if x.v < 0 then ⟨0, by decide⟩ else x
/-- the sum when the good set is not used -/
def posV (R : TM) (p q : Pos) (c : Chd) : TM :=
  let e := (shr 19 ((clS (q.sub p)).mul ((pos0 c.L0.hi).add (pos0 c.L1.hi)))).add (⟨1, by decide⟩ : I64 1)
  let k := cl30 e.v
  if k.v == e.v && c.L0.ok && c.L1.ok then TM.addc R k else TM.bad
/-- `2 ∫ J ≤ (q - p) max V2`, `V2 ≤ 45734 / 2^26` -/
def capV (R : TM) (p q : Pos) : TM := posV R p q ⟨true, TM.cst ⟨45734, by decide⟩, TM.cst ⟨45734, by decide⟩⟩
/-- `(T - p) / (q - p)` -/
def rel (T : TM) (p q : Pos) : TM :=
  let h := q.sub p
  if hh : (1 : Int64) ≤ h.v then
    let f := fun (x : I64 BB) => dv (x.mul TM.S1) h hh
    mk6 T.ok (dv ((T.c.sub p).mul TM.S1) h hh) (f T.l0) (f T.l1) (f T.l2) (f T.l3) ((f T.r).add (⟨6, by decide⟩ : I64 6))
  else TM.bad
/-- good directions between `Ta` and `Tb`; `ma`, `mb`: whether the ends lie in the piece -/
def trapV (R : TM) (p q : Pos) (c : Chd) (ma mb : Bool) (Ta Tb : TM) : TM :=
  let h := (clS (q.sub p)).wk 2147483648
  if !ma && !mb then
    if Ta.ok && Tb.ok && decide (0 ≤ Ta.r.v) && decide (0 ≤ Tb.r.v) && decide (Ta.hi.v ≤ p.v) && decide (q.v ≤ Tb.lo.v) then R.add (TM.mulk 19 (c.L0.add c.L1) h) else TM.bad
  else
    let ta := if ma then rel Ta p q else TM.cst (⟨0, by decide⟩ : I64 BB)
    let tb := if mb then rel Tb p q else TM.cst (TM.S1.wk BB)
    let d := c.L1.sub c.L0
    let sgn := fun (t : TM) => if 0 ≤ t.lo.v && t.hi.v ≤ 67108864 then true else let l := c.L0.add (d.mul t); l.ok && decide (l.hi.v ≤ 0)
    if Ta.ok && Tb.ok && decide (0 ≤ Ta.r.v) && decide (0 ≤ Tb.r.v) && (if ma then decide (p.v ≤ Ta.lo.v) else decide (Ta.hi.v ≤ p.v)) && (if mb then decide (Tb.hi.v ≤ q.v) else decide (q.v ≤ Tb.lo.v))
        && c.L0.ok && c.L1.ok && decide (c.L0.hi.v ≤ 0) && decide (c.L1.hi.v ≤ 0) && sgn ta && sgn tb then
      R.add (TM.mulk 19 ((tb.sub ta).mul ((c.L0.add c.L0).add (d.mul (ta.add tb)))) h)
    else TM.bad

/-! ### Rules and the planner -/
/-- the tests of all discs that end on the left (`r = true`) or on the right of the point `m` -/
@[inline] def lefty (d : Act) (m : Float) : Bool := decide (d.hi ≤ m)
def sideAll (A : Array Act) (T : TM) (r : Bool) (m : Float) : Nat → Side
  | 0 => ⟨true, 0⟩
  | i + 1 =>
    let o := sideAll A T r m i
    let d := A[i]!
    if d.cut && (lefty d m == r) then
      let s := side d T r
      if s.ok then o else ⟨false, if o.sh < s.sh then s.sh else o.sh⟩
    else o
/-- the values at both ends belong to a disc of the partner `pt`, if they are used -/
def Vx (A : Array Act) (pt : Nat) (ux : Bool) (p q : Pos) (x0 x1 : TM) : Prop := ux = true → ∃ i : Nat, i < A.size ∧ A[i]!.pt = pt ∧ x0 = satV A[i]! p ∧ x1 = satV A[i]! q ∧ x0.ok = true ∧ x1.ok = true
/-- the rules: `P pos R` = the integral over `[0, pos]` is at most `R` -/
structure Rules (A : Array Act) (P : Pos → TM → Prop) : Prop where
  cap : ∀ (p : Pos) (R : TM) (q : Pos), P p R → p.v < q.v → P q (capV R p q)
  zero : ∀ (p : Pos) (R : TM) (i : Nat) (q : Pos), P p R → p.v < q.v → i < A.size → badAt A[i]! p = true → badAt A[i]! q = true → P q R
  pos : ∀ (p : Pos) (R : TM) (q : Pos) (ux uy : Bool) (x0 x1 y0 y1 : TM), P p R → p.v < q.v → Vx A 0 ux p q x0 x1 → Vx A 1 uy p q y0 y1 →
    (chord p q ux x0 x1 uy y0 y1).ok = true → P q (posV R p q (chord p q ux x0 x1 uy y0 y1))
  trap : ∀ (p : Pos) (R : TM) (q : Pos) (ux uy : Bool) (x0 x1 y0 y1 : TM) (ma mb : Bool) (Ta Tb : TM) (m : Float), P p R → p.v < q.v → Vx A 0 ux p q x0 x1 → Vx A 1 uy p q y0 y1 →
    (chord p q ux x0 x1 uy y0 y1).ok = true → (sideAll A Ta true m A.size).ok = true → (sideAll A Tb false m A.size).ok = true →
    P q (trapV R p q (chord p q ux x0 x1 uy y0 y1) ma mb Ta Tb)

section planner
variable {A : Array Act} {P : Pos → TM → Prop}
structure St (P : Pos → TM → Prop) where
  pos : Pos
  R : TM
  h : P pos R
/-- a value of `satV` that was computed before -/
structure Sv (A : Array Act) where
  i : Nat
  u : Pos
  s : TM
  h : s = satV A[i]! u
@[inline] def Sv.mk' (A : Array Act) (i : Nat) (u : Pos) : Sv A := ⟨i, u, satV A[i]! u, rfl⟩
/-- the hint `N / (a + u b)`, nearest disc of a partner -/
def near (A : Array Act) (pt : Nat) (u : Float) : Nat × Float := Id.run do
  let mut b := k1p03
  let mut j := 99
  for h : i in [0:A.size] do
    let d := A[i]
    if d.pt == pt then
      let y := d.af + u * d.bf
      if y > k1em3 then
        let t := d.Nf / y
        if t < b then b := t; j := i
  return (j, b)
/-- hint: `V` at the center -/
def vtr (A : Array Act) (u : Float) : Float :=
  let a := (near A 0 u).2; let b := (near A 1 u).2
  let a := if a > 1 then 1 else a; let b := if b > 1 then 1 else b
  let w := 1 + u * u / 3
  let hi := if a < b then b else a; let lo := if a < b then a else b
  (phF wKi w + phF wAi (hi * hi * w) + phF wBi (lo * lo * w)) / w * k9p5367431640625em7
structure Two (A : Array Act) (p q : Pos) where
  ux : Bool
  uy : Bool
  x0 : TM
  x1 : TM
  y0 : TM
  y1 : TM
  hx : Vx A 0 ux p q x0 x1
  hy : Vx A 1 uy p q y0 y1
  /-- values at `q` -/
  sx : Option (Sv A)
  sy : Option (Sv A)
  c : Chd
  hc : c = chord p q ux x0 x1 uy y0 y1
@[inline] def sv (A : Array Act) (o : Option (Sv A)) (i : Nat) (u : Pos) : {s : Sv A // s.i = i ∧ s.u = u} :=
  match o with
  | none => ⟨Sv.mk' A i u, rfl, rfl⟩
  | some s => if h : s.i = i ∧ s.u.v = u.v then ⟨⟨i, u, s.s, by obtain ⟨si, su, ss, sh⟩ := s; obtain ⟨su, hu⟩ := su; obtain ⟨h1, h2⟩ := h; subst h1; subst h2; exact sh⟩, rfl, rfl⟩ else ⟨Sv.mk' A i u, rfl, rfl⟩
structure Vl (A : Array Act) (pt : Nat) (p q : Pos) where
  u : Bool
  x0 : TM
  x1 : TM
  h : Vx A pt u p q x0 x1
  s : Option (Sv A)
def vl (A : Array Act) (pt : Nat) (p q : Pos) (m : Float) (o : Option (Sv A)) : Vl A pt p q :=
  let i := (near A pt m).1
  if h : i < A.size ∧ A[i]!.pt = pt then
    let x0 := sv A o i p; let x1 := sv A none i q
    if hk : x0.1.s.ok = true ∧ x1.1.s.ok = true ∧ x0.1.s.hf < k50 ∧ x1.1.s.hf < k50 then
      ⟨true, x0.1.s, x1.1.s, fun _ => ⟨i, h.1, h.2, by rw [x0.1.h, x0.2.1, x0.2.2], by rw [x1.1.h, x1.2.1, x1.2.2], hk.1, hk.2.1⟩, some x1.1⟩
    else ⟨false, TM.bad, TM.bad, fun h => (by cases h), none⟩
  else ⟨false, TM.bad, TM.bad, fun h => (by cases h), none⟩
/-- the chord with the discs that are nearest in the middle -/
def two (A : Array Act) (p q : Pos) (ox oy : Option (Sv A)) : Two A p q :=
  let m := (toF p + toF q) * k0p5
  let X := vl A 0 p q m ox; let Y := vl A 1 p q m oy
  ⟨X.u, Y.u, X.x0, X.x1, Y.x0, Y.x1, X.h, Y.h, X.s, Y.s, chord p q X.u X.x0 X.x1 Y.u Y.x0 Y.x1, rfl⟩

/-! the steps -/
@[inline] def stPos (H : Rules A P) (s : St P) (q : Pos) (t : Two A s.pos q) : Option (St P) :=
  if h : s.pos.v < q.v then
    if h2 : t.c.ok = true then some ⟨q, posV s.R s.pos q t.c, by have := H.pos _ _ q _ _ _ _ _ _ s.h h t.hx t.hy (by rw [← t.hc]; exact h2); rwa [← t.hc] at this⟩
    else some ⟨q, capV s.R s.pos q, H.cap _ _ q s.h h⟩
  else none
/-- end of the good part -/
structure Endp (A : Array Act) (r : Bool) (m : Float) where
  T : TM
  h : (sideAll A T r m A.size).ok = true
@[inline] def stTrap (H : Rules A P) (s : St P) (q : Pos) (t : Two A s.pos q) {m : Float} (a : Endp A true m) (b : Endp A false m) (ma mb : Bool) : Option (St P) :=
  if h : s.pos.v < q.v ∧ t.c.ok = true then
    let R := trapV s.R s.pos q t.c ma mb a.T b.T
    if R.ok then some ⟨q, trapV s.R s.pos q t.c ma mb a.T b.T, by have := H.trap _ _ q _ _ _ _ _ _ ma mb _ _ m s.h h.1 t.hx t.hy (by rw [← t.hc]; exact h.2) a.h b.h; rwa [← t.hc] at this⟩ else none
  else none
/-- a piece with moving ends, or without use of the good set -/
def gap (H : Rules A P) (s : St P) (q : Pos) {m : Float} (a : Endp A true m) (b : Endp A false m) (ma mb : Bool) : Option (St P) :=
  if s.pos.v < q.v then
    let t := two A s.pos q none none
    match stTrap H s q t a b ma mb with
    | some r => some r
    | none => stPos H s q t
  else some s
structure SmS (A : Array Act) (P : Pos → TM → Prop) where
  s : St P
  x : Option (Sv A)
  y : Option (Sv A)
def K3 : Float := 2886.751345948129
/-- the inner part of a gap; `f0`, `f1`: hints -/
partial def smooth (H : Rules A P) {m : Float} (a : Endp A true m) (b : Endp A false m) (tol : Float) (c : SmS A P) (q : Pos) (f0 f1 : Float) : Option (SmS A P) :=
  let p := c.s.pos
  if p.v < q.v then
    let h := toF q - toF p
    let mid := fpos ((toF p + toF q) * k0p5)
    let fm := vtr A (toF mid)
    let t := two A p q c.x c.y
    let v := h * k0p5 * (toF t.c.L0.c + toF t.c.L1.c)
    let e1 := (f0 + 4 * fm + f1) / 6; let e2 := (f0 + 2 * fm + f1) / 4
    let e := h * (if e1 < e2 then e1 else e2)
    if h > k0p002 && (h > k0p125 || (v - e) * K3 > tol || !t.c.ok) then
      match smooth H a b tol c mid f0 fm with
      | some c' => smooth H a b tol c' q fm f1
      | none => none
    else
      match stTrap H c.s q t a b false false with
      | some r => some ⟨r, t.sx, t.sy⟩
      | none => match stPos H c.s q t with
        | some r => some ⟨r, t.sx, t.sy⟩
        | none => none
  else some c
/-- the bad part up to `q`, disc by disc -/
partial def zeros (H : Rules A P) (s : St P) (q : Pos) (n : Nat) : Option (St P) :=
  if s.pos.v < q.v then
    if n = 0 then none else
    let u := toF s.pos
    let best : Nat × Pos := Id.run do
      let mut b : Nat × Pos := (0, s.pos)
      for h : i in [0:A.size] do
        let d := A[i]
        if d.lo < u && d.hi > u then
          if badAt d s.pos then
            let mut t := if d.hi < toF q then fpos d.hi else q
            for _ in [0:6] do
              if t.v ≤ b.2.v then break
              let g := badF d t
              if g < 0 then
                b := (i, t); break
              let tf := toF t
              let fp := Float.abs (d.Nf * tf / (3 * Float.sqrt (1 + tf * tf / 3)) - d.bf)
              let st := g / (if fp < k0p02 then k0p02 else fp) * k1p05
              t := fpos (tf - (if st < k1em6 then k1em6 else st))
      return b
    if h : s.pos.v < best.2.v ∧ best.1 < A.size ∧ badAt A[best.1]! s.pos = true ∧ badAt A[best.1]! best.2 = true then
      zeros H ⟨best.2, s.R, H.zero _ _ best.1 _ s.h h.1 h.2.1 h.2.2.1 h.2.2.2⟩ q (n - 1)
    else
      let u1 := fpos (u + k0p01)
      let u1 := if u1.v < q.v then u1 else q
      match stPos H s u1 (two A s.pos u1 none none) with
      | some r => zeros H r q (n - 1)
      | none => none
  else some s
/-- into the bad part, from `u` in the direction `-sd`, until the disc cuts for sure -/
def inner (d : Act) (u : Float) (r : Bool) (lim : Float) : Float := Id.run do
  let mut t := u
  for _ in [0:6] do
    if (if r then t ≤ lim else t ≥ lim) then return u
    let g := badF d (fpos t)
    if g < 0 then return t
    let fp := Float.abs (d.Nf * t / (3 * Float.sqrt (1 + t * t / 3)) - d.bf)
    let st := g / (if fp < k0p02 then k0p02 else fp) * k1p05
    let st := if st < k1em6 then k1em6 else st
    t := if r then t - st else t + st
  return u
/-- affine bound of `max T e` or `min T e` -/
def clip (T : TM) (r : Bool) (e : Pos) : TM :=
  let lo := T.lf; let hi := T.hf; let ef := toF e
  if r then
    if ef ≤ lo then T else if hi ≤ ef then TM.cst (e.wk BB) else
      let m := (hi - ef) / (hi - lo)
      ((T.addc (cl30 (nw (cl30 T.lo.v)).v)).mulk 26 ((ps (m * fS).toInt64).wk 2147483648)).addc (cl30 (e.v + 8))
  else
    if hi ≤ ef then T else if ef ≤ lo then TM.cst (e.wk BB) else
      let m := (ef - lo) / (hi - lo)
      ((T.addc (cl30 (nw (cl30 T.hi.v)).v)).mulk 26 ((ps (m * fS).toInt64).wk 2147483648)).addc (cl30 (e.v - 8))
/-- an affine end near the root for the disc `d` -/
def root (d : Act) (r : Bool) (g : Float) : Option TM :=
  let N := d.Nf; let sn := Float.sqrt N; let er := d.N.Lf / (2 * sn)
  let f := if sn > k1p7 then
      let a := 2 - k0p6 * er; let b := 4 - sn - k1p3 * er
      let rt := if a < b then a else b
      if rt < sn then rt / sn else 1
    else 1
  let N1 := N * f * f; let a1 := d.af * f; let b1 := d.bf * f
  let dd := N1 * N1 * (b1 * b1 + a1 * a1 / 3 - N1 * N1 / 3)
  let qa := N1 * N1 / 3 - b1 * b1
  if dd ≤ 0 then none else
  let dd := Float.sqrt dd
  let qa := if Float.abs qa < k1em12 then k1em12 else qa
  let u1 := (a1 * b1 + dd) / qa; let u2 := (a1 * b1 - dd) / qa
  let ro := fun (u : Float) => Float.sqrt (1 + u * u / 3)
  let F := fun (u : Float) => Float.abs (N1 * ro u - a1 - u * b1)
  let Fp := fun (u : Float) => N1 * u / (3 * ro u) - b1
  let good := fun (u : Float) => F u < k1em6 && (if r then Fp u > 0 else Fp u < 0)
  let g1 := good u1; let g2 := good u2
  if !g1 && !g2 then none else
  let u := if g1 then (if g2 && Float.abs (u2 - g) < Float.abs (u1 - g) then u2 else u1) else u2
  if u < -1 || u > 2 then none else
  let fp := Fp u; let rh := ro u
  let l := fun (n a b : I64 BB) => ofF (-(rh * f * toF n - (toF a + u * toF b)) / fp)
  let c := u - (rh * f * (N - N * f) * 2 - (d.af * (1 - f) + u * d.bf * (1 - f))) / fp
  let T : TM := ⟨ofF c, l d.N.l0 d.a.l0 d.b.l0, l d.N.l1 d.a.l1 d.b.l1, l d.N.l2 d.a.l2 d.b.l2, l d.N.l3 d.a.l3 d.b.l3, TM.zz, true⟩
  if T.Lf > k0p4 then none else some T
/-- shifts the end until the tests succeed -/
partial def fixEnd (A : Array Act) (r : Bool) (m : Float) (e : Pos) (T : TM) (n : Nat) : Option (Endp A r m) :=
  let T' := clip T r e
  let s := sideAll A T' r m A.size
  if h : s.ok = true then some ⟨T', h⟩ else
    if n ≥ 8 then none else
      let sh := s.sh * (k1p1 + n.toFloat) + k1em7
      fixEnd A r m e (T.addc (ofF (if r then sh else -sh))) (n + 1)
def mkEnd (A : Array Act) (r : Bool) (m : Float) (e : Pos) (i : Nat) (g : Float) : Option (Endp A r m) :=
  if i < A.size then
    match root A[i]! r g with
    | none => none
    | some T => fixEnd A r m e T 0
  else fixEnd A r m e (TM.cst (e.wk BB)) 0
/-- hint: the end of the bad part that contains `cur`, and its last disc -/
partial def ext (A : Array Act) (cur : Float) (ma : Nat) (n : Nat) : Float × Nat :=
  let q := Id.run do
    let mut c := cur; let mut k := ma
    for h : i in [0:A.size] do
      let d := A[i]
      if d.cut && d.lo ≤ c && d.hi > c then c := d.hi; k := i
    return (c, k)
  if n = 0 || q.1 == cur then q else ext A q.1 q.2 (n - 1)
/-- without the good set -/
partial def rough (H : Rules A P) (s : St P) (q : Pos) : Option (St P) :=
  if s.pos.v < q.v then
    let u1 := fpos (toF s.pos + k0p05)
    let u1 := if u1.v < q.v then u1 else q
    match stPos H s u1 (two A s.pos u1 none none) with
    | some r => rough H r q
    | none => none
  else some s
def fmax (a b : Float) : Float := if a < b then b else a
def fmin (a b : Float) : Float := if a < b then a else b
partial def gaps (H : Rules A P) (tol : Float) (s : St P) (cur : Float) (ma : Nat) (n : Nat) : Option (St P) :=
  if n = 0 then none else
  if cur ≥ 1 then zeros H s p1 400 else
  let g : Float × Nat := Id.run do
    let mut g := k1p0; let mut mb := 99
    for h : i in [0:A.size] do
      let d := A[i]
      if d.cut && d.lo ≥ cur && d.lo < g && i != ma && d.hi > cur then g := d.lo; mb := i
    return (g, mb)
  let gr := g.1; let mb := g.2
  let m := (cur + gr) * k0p5
  let r : Option (St P) :=
    match mkEnd A true m s.pos ma cur, mkEnd A false m p1 mb gr with
    | some a, some b =>
      let ps' := toF s.pos
      let q0 := fmax ps' a.T.lf; let q1 := fmax q0 a.T.hf
      let r0 := fmax ps' b.T.lf; let r1 := fmin 1 (fmax r0 b.T.hf)
      let q0 := if ma < A.size then fmax ps' (inner A[ma]! q0 true ps') else q0
      let r1 := if mb < A.size then fmax r0 (inner A[mb]! r1 false 1) else r1
      let q0 := if q0 ≤ ps' then s.pos else fpos (q0 - k3em8)
      let r1 := if r1 ≥ 1 then p1 else fpos (r1 + k3em8)
      if r0 ≤ q1 then
        let q := if r1.v ≤ q0.v then fpos (toF q0 + k1em4) else r1
        if q0.v < q.v then
          match zeros H s q0 400 with
          | some s => gap H s q a b (decide (q0.v < p1.v) && ma < A.size) (decide (mb < A.size))
          | none => none
        else some s
      else
        match zeros H s q0 400 with
        | none => none
        | some s =>
          let q1 := fpos (q1 + k3em8); let r0 := if mb < A.size then fpos (r0 - k3em8) else p1
          match (if ma < A.size then gap H s q1 a b true false else some s) with
          | none => none
          | some s =>
            match smooth H a b tol ⟨s, none, none⟩ r0 (vtr A (toF s.pos)) (vtr A (toF r0)) with
            | none => none
            | some c' => if mb < A.size then gap H c'.s r1 a b false true else some c'.s
    | _, _ =>
      match zeros H s (fpos cur) 400 with
      | none => none
      | some s => rough H s (fpos gr)
  match r with
  | none => none
  | some s =>
    if mb < A.size then
      let e := ext A A[mb]!.hi mb 14
      gaps H tol s e.1 e.2 (n - 1)
    else zeros H s p1 400
/-- **the integral over all directions of a half sector** -/
def chart (H : Rules A P) (h0 : P p0 (TM.cst TM.zz)) (tol : Float) : Option {R : TM // P p1 R} :=
  let e := ext A 0 99 14
  match gaps H tol ⟨p0, TM.cst TM.zz, h0⟩ e.1 e.2 64 with
  | none => none
  | some s => if h : s.pos.v = p1.v then some ⟨s.R, by obtain ⟨⟨a, b⟩, c, d⟩ := s; subst h; exact d⟩ else none
end planner
end SigmaFifteen.FarR.Pair
