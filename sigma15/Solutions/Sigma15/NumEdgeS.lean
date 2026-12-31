import Solutions.Sigma15.NumS
/-!
# The integer checker: pieces cut by the hexagon (kernel definitions)

The piece: directions `[uc - uh, uc + uh)` in table angles, squared distances from `L = la / ld` to `1 / cos² u = 1 + tan² u`. With `F u = tan u - L u` the coordinate `x` is
`2 (F u - F u₀) / (F u₁ - F u₀) - 1`. A hint is the polynomial `V x` close to `tan u`; it is checked by the differential equation `V' (1 + V² - L) = c (1 + V²)` and at the ends,
so that no expansion of the tangent is needed. The rest is algebra: the squared distance is `(L (1 - y) + (1 + V²) (1 + y)) / 2`, the first coordinate `X` satisfies `X² (1 + V²) = s`, the
second is `X V`. The polynomials are lists of integers (lowest coefficient first), in two variables lists of lists (outer index: power of `y`); they are bounded by
the sum of the absolute coefficients in the Chebyshev basis. Scales: `2 ^ 40` for `V`, `2 ^ 28` for the box.
-/
set_option autoImplicit false
namespace SigmaFifteen.Num

/-! ### Polynomials -/
/-- termwise sum -/
def addG {α : Type} (f : α → α → α) : List α → List α → List α
  | [], b => b
  | a :: p, b => match b with
    | [] => a :: p
    | c :: q => f a c :: addG f p q
def mapG {α β : Type} (f : α → β) : List α → List β
  | [] => []
  | a :: p => f a :: mapG f p
def addL : List Int → List Int → List Int := addG Int.add
/-- times a natural number -/
def smL (c : ℕ) : List Int → List Int := mapG (Int.mul (Int.ofNat c))
def negL : List Int → List Int := mapG Int.neg
def mulL : List Int → List Int → List Int
  | [], _ => []
  | a :: p, q => addL (mapG (Int.mul a) q) (Int.ofNat 0 :: mulL p q)
/-- the derivative -/
def derL : List Int → List Int
  | [] => []
  | _ :: p => addL p (Int.ofNat 0 :: derL p)
def lenG {α : Type} : List α → ℕ
  | [] => 0
  | _ :: p => lenG p +' 1
def hdG {α : Type} (z : α) : List α → α
  | [] => z
  | a :: _ => a
def tlG {α : Type} : List α → List α
  | [] => []
  | _ :: p => p
/-- `2 x` times a polynomial in the Chebyshev basis: `2 x T_k = T_(k + 1) + T_(k - 1)`, `T_(- 1) = T_1` -/
def dblX {α : Type} (f : α → α → α) (z : α) (l : List α) : List α := addG f (z :: l) (addG f (tlG l) [z, hdG z l])
/-- `2 ^ length` times the polynomial, in the Chebyshev basis -/
def chG {α : Type} (f : α → α → α) (s : ℕ → α → α) (z : α) : List α → List α
  | [] => []
  | a :: p => addG f [s (1 <<' (lenG p +' 1)) a] (dblX f z (chG f s z p))
def sabs : List Int → ℕ
  | [] => 0
  | a :: p => Int.natAbs a +' sabs p
/-- bound of a polynomial on `[-1, 1]` -/
def bd1 (p : List Int) : ℕ := sabs (chG Int.add (fun c => Int.mul (Int.ofNat c)) (Int.ofNat 0) p) >>' lenG p +' 1
/-- two variables -/
def addR : List (List Int) → List (List Int) → List (List Int) := addG addL
def mulR : List (List Int) → List (List Int) → List (List Int)
  | [], _ => []
  | a :: p, q => addR (mapG (mulL a) q) ([] :: mulR p q)
def smR (c : ℕ) : List (List Int) → List (List Int) := mapG (smL c)
def negR : List (List Int) → List (List Int) := mapG negL
def sbd : List (List Int) → ℕ
  | [] => 0
  | a :: p => bd1 a +' sbd p
/-- bound on the square -/
def bd2 (p : List (List Int)) : ℕ := sbd (chG addL smL [] p) >>' lenG p +' 1

/-! ### Boxes -/
/-- the packed coefficients at `1, x, y, x², x y, y²` -/
def pkE (b x y xx xy yy : ℕ) : ℕ := b +' x <<' 1120 +' y <<' 1280 +' xx <<' 2240 +' xy <<' 2400 +' yy <<' 2560
/-- `a` is the packed polynomial with the coefficients `p - n` -/
def repE (a p n : ℕ) : Bool := Nat.blt a PM && Nat.beq ((a +' n) %' PM) (p %' PM)
/-- positive and negative part of the coefficient `k` of a biased polynomial -/
def ceP (z k : ℕ) : ℕ := lane z k -' c0
def ceN (z k : ℕ) : ℕ := c0 -' lane z k
def ceZ (z k : ℕ) : Int := Int.subNatNat (ceP z k) (ceN z k)
def ceA (z k : ℕ) : ℕ := ceP z k +' ceN z k
/-- the coefficients as a polynomial in two variables -/
def rowsE (z : ℕ) : List (List Int) := [[ceZ z 0, ceZ z 7, ceZ z 14], [ceZ z 8, ceZ z 15], [ceZ z 16]]
/-- `z` is the biased form of the polynomial `a`: no other coefficients, all of them at most `2 ^ 29` -/
def polE (a z : ℕ) : Bool := repE a (pkE (ceP z 0) (ceP z 7) (ceP z 8) (ceP z 14) (ceP z 15) (ceP z 16)) (pkE (ceN z 0) (ceN z 7) (ceN z 8) (ceN z 14) (ceN z 15) (ceN z 16)) &&
  Nat.ble (ceA z 0) 536870912 && Nat.ble (ceA z 7) 536870912 && Nat.ble (ceA z 8) 536870912 && Nat.ble (ceA z 14) 536870912 && Nat.ble (ceA z 15) 536870912 && Nat.ble (ceA z 16) 536870912
/-- and `na` is minus the polynomial -/
def polN (na z : ℕ) : Bool := repE na (pkE (ceN z 0) (ceN z 7) (ceN z 8) (ceN z 14) (ceN z 15) (ceN z 16)) (pkE (ceP z 0) (ceP z 7) (ceP z 8) (ceP z 14) (ceP z 15) (ceP z 16))
def lin1 (z : ℕ) : ℕ := ceA z 7 +' ceA z 8
def quad2 (z : ℕ) : ℕ := ceA z 14 +' ceA z 15 +' ceA z 16
/-- lower bound on the square -/
def lowE (z : ℕ) : ℕ := ceP z 0 -' (ceN z 0 +' (lin1 z +' quad2 z))
/-- form and sizes of a box -/
def frmE (b : Box) (X Y Q : ℕ) : Bool := polE b.Yx X && polE b.Yy Y && polE b.Q Q && polN b.NYx X && polN b.NYy Y &&
  Nat.ble (lin1 X +' lin1 Y) b.a1 && Nat.ble (quad2 X +' quad2 Y) b.a2 && Nat.ble (quad2 Q) b.q2 &&
  Nat.ble b.a1 134217728 && Nat.ble b.a2 67108864 && Nat.ble b.eY 16777216 && Nat.ble b.q2 67108864 && Nat.ble b.eq 16777216

/-! ### The check -/
/-- scale of the tangent: `2 ^ 40`, and its square -/
def U40 : ℕ := 1099511627776
def U80 : ℕ := 1208925819614629174706176
/-- `P / U80 = 1 + V²` -/
def onep (V : List Int) : List Int := addL [Int.ofNat U80] (mulL V V)
/-- The distance: `Q² ≈ σ`, where `s` has the scale `dn 2 ^ 80`; `et` bounds the error of `V`. -/
def qChk (Q : ℕ) (σ : List (List Int)) (dn m1 et eq : ℕ) : Bool :=
  Nat.ble 1 (lowE Q) && (fun A => Nat.ble (72057594037927936 *' (A +' 2 *' dn *' m1 *' et)) (dn *' U80 *' eq *' (lowE Q +' 268435456)))
    (bd2 (addR (smR (dn *' 16777216) (mulR (rowsE Q) (rowsE Q))) (negR σ)))
/-- The point: `X² (1 + V²) ≈ σ` up to `ex`, `Y ≈ X V`. -/
def pChk (X Y : ℕ) (V P : List Int) (σ : List (List Int)) (dn m0 m1 et ex eY : ℕ) : Bool :=
  Nat.ble (72057594037927936 *' bd2 (addR (smR (dn *' 16777216) (mulR (mulR (rowsE X) (rowsE X)) [P])) (negR (smR U80 σ))))
    (ex *' ((U80 +' m0 *' m0) *' lowE X +' U80 *' 268435456) *' (dn *' U80)) &&
  Nat.ble 1 (lowE X) && Nat.ble (et /' 1024 +' 1) eY &&
  (fun I E => Nat.ble (ex *' ex *' U80 +' I *' I) (E *' E *' U80))
    (ex *' m1 +' bd2 (addR (smR U40 (rowsE Y)) (negR (mulR (rowsE X) [V])))) (eY -' (et /' 1024 +' 1))
/-- hints: `k = tan` of the half width, the constant `c`, range `m0, m1` of the tangent, its error `et` (scale `2 ^ 40`), errors of the first coordinates (scale `2 ^ 28`), and the polynomial `V - T` -/
structure EdgeH where
  k : ℕ
  c : ℕ
  m0 : ℕ
  m1 : ℕ
  et : ℕ
  ex : ℕ
  exM : ℕ
  nu : List Int
/-- error of `arctan (k / 2 ^ 40)` against `uh` table angles, unit `2 ^ (- 40)` -/
def atE (k uh : ℕ) : ℕ :=
  (adist (15 *' k *' (U80 *' U80) +' 3 *' (k *' k *' k *' k *' k)) (5 *' (k *' k *' k) *' U80 +' 15 *' uh *' STEP *' (U80 *' U80)) +'
    3 *' (k *' k *' k *' k *' k *' k *' k) /' U80) /' (15 *' (U80 *' U80)) +' uh +' 2
/-- values at `1` and `- 1` -/
def valP : List Int → Int
  | [] => Int.ofNat 0
  | a :: p => Int.add a (valP p)
def valM : List Int → Int
  | [] => Int.ofNat 0
  | a :: p => Int.add a (Int.neg (valM p))
/-- `a ≤ b` for a natural number and an integer -/
def leZ (a : ℕ) (b : Int) : Bool := match b with
  | .ofNat n => Nat.ble a n
  | .negSucc _ => false
/-- `b ≤ a` -/
def geZ (b : Int) (a : ℕ) : Bool := match b with
  | .ofNat n => Nat.ble n a
  | .negSucc _ => true
/-- error of the angles at the ends, from the values of `V` there; `8192`: the table -/
def endE (T k uh : ℕ) (p q : Int) : ℕ :=
  nmax (Int.natAbs (Int.add (Int.mul p (Int.ofNat (U80 -' T *' k))) (Int.neg (Int.ofNat ((T +' k) *' U80)))) /' (U80 -' T *' k))
    (Int.natAbs (Int.add (Int.mul q (Int.ofNat (U80 +' T *' k))) (Int.neg (Int.ofNat ((T -' k) *' U80)))) /' (U80 +' T *' k)) +' 8193 +' atE k uh
/-- the polynomial `V` of the tangent -/
def tanChk (V : List Int) (P : List Int) (T uh la ld : ℕ) (H : EdgeH) : Bool :=
  (fun p q => (fun E wl wh => Nat.ble (H.m0 +' 2 *' E) (Int.toNat q) && Nat.ble (Int.toNat p +' 2 *' E) H.m1 && Nat.ble 1 (Int.toNat p) && Nat.ble 1 wl &&
      Nat.ble ((U80 +' H.m1 *' H.m1) *' (bd1 (addL (mulL (derL V) (addL (smL ld P) [Int.neg (Int.ofNat (la *' U80))])) (negL (smL (H.c *' ld) P))) +' wh *' E)) (H.et *' U80 *' wl))
      (endE T H.k uh p q) (ld *' (U80 +' H.m0 *' H.m0) -' la *' U80) (ld *' (U80 +' H.m1 *' H.m1) -' la *' U80))
    (valP V) (valM V) &&
  Nat.ble H.k T && Nat.ble (3 *' T) (2 *' U40) && Nat.ble (3 *' H.k) (2 *' U40) && Nat.ble (3 *' H.m1) (2 *' U40) &&
  leZ (H.m0 +' sabs (tlG V)) (hdG (Int.ofNat 0) V) && geZ (Int.add (hdG (Int.ofNat 0) V) (Int.ofNat (sabs (tlG V)))) H.m1
/-- tangents from the table, scale `2 ^ 39`, up and down; `e`: table entry -/
def tnU (e : ℕ) : ℕ := ((e /' 1073741824 -' 268435456 +' 1) <<' 39) /' (e %' 1073741824 -' 268435457) +' 1
def tnD (e : ℕ) : ℕ := ((e /' 1073741824 -' 268435457) <<' 39) /' (e %' 1073741824 -' 268435456 +' 1)
/-- the area -/
def arChk (e0 e1 uh la ld v0 v1 : ℕ) : Bool :=
  Nat.ble 268435458 (e0 %' 1073741824) && Nat.ble 268435458 (e1 %' 1073741824) &&
  Nat.ble (ld *' tnU e1) (ld *' v1 +' la *' uh *' (STEP -' 1) +' ld *' tnD e0) &&
  Nat.ble (ld *' v0 +' ld *' tnU e0 +' la *' uh *' (STEP +' 1)) (ld *' tnD e1)
/-- the check with the center's tangent `T` and the polynomials given -/
def edgeC (b bM : Box) (uh la ld T : ℕ) (H : EdgeH) (V : List Int) : Bool :=
  (fun P => tanChk V P T uh la ld H &&
    (fun X Y Q XM YM QM => frmE b X Y Q && frmE bM XM YM QM && Nat.beq (ceP QM 0) 268435456 && Nat.beq (ceN QM 0 +' (lin1 QM +' quad2 QM)) 0 &&
      pChk XM YM V P [[Int.ofNat U80]] 1 H.m0 H.m1 H.et H.exM bM.eY &&
      (fun σ => qChk Q σ (2 *' ld) H.m1 H.et b.eq && pChk X Y V P σ (2 *' ld) H.m0 H.m1 H.et H.ex b.eY)
        [addL (smL ld P) [Int.ofNat (la *' U80)], addL (smL ld P) [Int.neg (Int.ofNat (la *' U80))]])
    (bias b.Yx) (bias b.Yy) (bias b.Q) (bias bM.Yx) (bias bM.Yy) (bias bM.Q)) (onep V)
/-- **The check of a cut piece**: `b` box of the points, `bM` box of their directions, area between `v0` and `v1` (unit `1 / (√3 2 ^ 40)`) -/
def edgeChk (tab : ℕ) (b bM : Box) (uc uh la ld v0 v1 : ℕ) (H : EdgeH) : Bool :=
  Nat.ble 1 uh && Nat.ble uh uc && Nat.ble (uc +' uh) 256 && Nat.ble 1 ld && Nat.ble ld la &&
  arChk (entry tab (uc -' uh)) (entry tab (uc +' uh)) uh la ld v0 v1 &&
  (fun e => Nat.ble 268435457 (e %' 1073741824) && Nat.ble 268435456 (e /' 1073741824) &&
    (fun T => edgeC b bM uh la ld T H (addL [Int.ofNat T] H.nu)) (((e /' 1073741824 -' 268435456) <<' 40) /' (e %' 1073741824 -' 268435456))) (entry tab uc)

/-! ### The directions of a full region -/
/-- a coordinate `c (1 - θ² / 2) ± d θ` against the absolute coefficients `z0, z1, z3`; `L = 2 ^ 29 th`, `M = th²` -/
def devU (c d L M z0 z1 z3 : ℕ) : ℕ := adist (c *' 144115188075855872) (144115188075855872 *' z0) +' adist (d *' L) (144115188075855872 *' z1) +' adist (c *' M) (144115188075855872 *' z3)
/-- the point of the unit circle; `th`: half width of the directions, scale `2 ^ 28` -/
def unitP (c s th eY x0 x1 x3 y0 y1 y3 : ℕ) : Bool :=
  (fun L M => (fun Z => Nat.ble Z (144115188075855872 *' eY) &&
      (fun E R I => Nat.ble (R *' R +' I *' I) (E *' E)) (144115188075855872 *' eY -' Z) (devU c s L M x0 x1 x3) (devU s c L M y0 y1 y3))
    (3 *' 144115188075855872 +' (M *' th /' 3 +' 1) +' (M *' M /' 2147483648 +' 1))) (536870912 *' th) (th *' th)
/-- `bM` is the box of the directions `uc - uh, …, uc + uh`, its distance is the constant `1` -/
def unitChk (tab : ℕ) (bM : Box) (uc uh : ℕ) : Bool :=
  (fun X Y Q e th => Nat.ble 268435456 (e %' 1073741824) && Nat.ble 268435456 (e /' 1073741824) &&
    frmE bM X Y Q && Nat.beq (ceP Q 0) 268435456 && Nat.beq (ceN Q 0 +' (lin1 Q +' quad2 Q)) 0 &&
    Nat.beq (ceN X 0 +' ceP X 7 +' ceA X 8 +' ceP X 14 +' ceA X 15 +' ceA X 16 +' (ceN Y 0 +' ceN Y 7 +' ceA Y 8 +' ceP Y 14 +' ceA Y 15 +' ceA Y 16)) 0 &&
    Nat.ble th 67108864 && Nat.ble (adist (uh *' STEP) (th *' 4096)) 2048 &&
    unitP (e %' 1073741824 -' 268435456) (e /' 1073741824 -' 268435456) th bM.eY (ceP X 0) (ceN X 7) (ceN X 14) (ceP Y 0) (ceP Y 7) (ceN Y 14))
    (bias bM.Yx) (bias bM.Yy) (bias bM.Q) (entry tab uc) ((uh *' STEP +' 2048) /' 4096)
end SigmaFifteen.Num
