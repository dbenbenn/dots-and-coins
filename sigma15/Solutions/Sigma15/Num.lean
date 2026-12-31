import Mathlib.Data.Nat.Notation
/-!
# The integer checker: definitions (`CHECKER.md`)

Everything here is evaluated by the kernel, so it uses the functions `Nat.add`, … themselves (through the notation `+'`, …): instances cost a factor 2 to 3.
-/
set_option autoImplicit false
namespace SigmaFifteen.Num

scoped infixl:65 " +' " => Nat.add
scoped infixl:65 " -' " => Nat.sub
scoped infixl:70 " *' " => Nat.mul
scoped infixl:70 " /' " => Nat.div
scoped infixl:70 " %' " => Nat.mod
scoped infixl:75 " <<' " => Nat.shiftLeft
scoped infixl:75 " >>' " => Nat.shiftRight
scoped infixl:72 " &' " => Nat.land

/-! ### Lanes -/
/-- lanewise `a - b`, cut at `0`: lanes of `w + 1` bits, `H` has the top bit of every lane, the lanes of `a` and `b` are below `2 ^ w` -/
def monus (w H a b : ℕ) : ℕ := (fun t => (fun m => t &' (m -' m >>' w)) (t &' H)) (a +' H -' b)
def lmax (w H a b : ℕ) : ℕ := b +' monus w H a b
def lmin (w H a b : ℕ) : ℕ := a -' monus w H a b
/-- rounded up -/
def cdiv (a b : ℕ) : ℕ := (a +' b -' 1) /' b
def nmax (a b : ℕ) : ℕ := a +' (b -' a)
def nmin (a b : ℕ) : ℕ := a -' (a -' b)
/-- `|a - b|` -/
def adist (a b : ℕ) : ℕ := (a -' b) +' (b -' a)

/-! ### Polynomials of degree 2 in `x, y, z`: lanes of 160 bits, `x, y, z` in the lanes 7, 8, 10; residues modulo `2 ^ 3360` -/
/-- the modulus: 21 lanes -/
def PM : ℕ := Nat.pow 2 3360
/-- `2 ^ 158` in the ten lanes in use -/
def PQ2 : ℕ := (1 <<' 158) *' (1 +' 1 <<' 1120 +' 1 <<' 1280 +' 1 <<' 1600 +' 1 <<' 2240 +' 1 <<' 2400 +' 1 <<' 2560 +' 1 <<' 2720 +' 1 <<' 2880 +' 1 <<' 3200)
/-- the top bits of the ten lanes -/
def PH : ℕ := PQ2 *' 2
def LB : ℕ := Nat.pow 2 160
def neg (a : ℕ) : ℕ := PM -' a
def mulM (a b : ℕ) : ℕ := (a *' b) %' PM
/-- the coefficients plus `2 ^ 158`, as natural lanes -/
def bias (a : ℕ) : ℕ := (a +' PQ2) %' PM
/-- lane `k` of a biased polynomial -/
def lane (a k : ℕ) : ℕ := (a >>' (160 *' k)) %' LB
/-- sum of the absolute values of the coefficients of a biased polynomial -/
def absSum (z : ℕ) : ℕ := (monus 159 PH z PQ2 +' monus 159 PH PQ2 z) %' (LB -' 1)
/-- `2 ^ 158` -/
def c0 : ℕ := Nat.pow 2 158

/-- A cell of distances, scale `2 ^ 28`: smallest and largest distance, half width, bound `r + 7/2` of the distances of the centers, the polynomial `r`, `r²` at scale `2 ^ 140`, error of the tables of cosine, sine and `√3`. -/
structure Cell where
  (rl rp rho Rp R R2 k0 : ℕ)
def mkCell (rc rho : ℕ) : Cell :=
  (fun R rp => (fun K => ⟨rc -' rho, rp, rho, rp +' 939524096, R, (R *' R) <<' 84, 8 *' K *' K +' 4 *' K *' (K +' 2) +' 16⟩) (((rp +' 939524096) >>' 28) +' 1)) (rc +' rho <<' 1600) (rc +' rho)

/-- A box of points: `-y` as polynomials (residues), `y ≈ Y` up to `eY`; `a1`, `a2` sums of the absolute linear and quadratic coefficients of both coordinates; `q = |y|` up to `eq` with the quadratic part `q2`. -/
structure Box where
  (Yx Yy NYx NYy a1 a2 eY Q q2 eq : ℕ)

/-- the polynomial `G` (scale `2 ^ 140`) and `V` (scale `2 ^ 56`), for the center `(X, J)` (residues, scale `2 ^ 28`) of squared length `N`, the unit vector `(c, s)` and the angle `θ` -/
def gV (b : Box) (X J c s : ℕ) : ℕ := mulM c (J +' b.NYy) +' mulM (neg s) (X +' b.NYx)
def gU (b : Box) (X J c s : ℕ) : ℕ := (c *' (X +' b.NYx) +' s *' (J +' b.NYy)) %' PM
def gT (b : Box) (C : Cell) (X J N : ℕ) : ℕ := C.R2 +' N <<' 140 +' neg (((X *' b.Yx +' J *' b.Yy) <<' 85) %' PM)
/-- `G` at the table angle -/
def gP0 (b : Box) (C : Cell) (X J N c s : ℕ) : ℕ := (gT b C X J N +' C.R *' (gU b X J c s <<' 57)) %' PM
def gPaux (T R U V θ : ℕ) : ℕ := (T +' R *' ((U <<' 57 +' (θ *' V) <<' 29 +' neg (mulM (mulM θ θ) U)) %' PM)) %' PM
def gP (b : Box) (C : Cell) (X J N c s θ : ℕ) : ℕ := gPaux (gT b C X J N) C.R (gU b X J c s) (gV b X J c s) θ

/-- twice the range of a biased polynomial, squares in `[0, 1]`: twice the center (`+ 5 c0`) and twice the radius -/
def rngC (z : ℕ) : ℕ := 2 *' lane z 0 +' lane z 14 +' lane z 16 +' lane z 20
def rngR (z : ℕ) : ℕ := 2 *' (absSum z -' adist (lane z 0) c0) -' (adist (lane z 14) c0 +' adist (lane z 16) c0 +' adist (lane z 20) c0)
/-- bound of `|G|`, scale `2 ^ 28` -/
def absG (z : ℕ) : ℕ := (adist (rngC z) (5 *' c0) +' rngR z) >>' 113 +' 1
/-- rounding up at scale `2 ^ 28` -/
def up (a : ℕ) : ℕ := a >>' 28 +' 1
/-- the error of `G` without that of the point: dropped terms, cubic terms, tables; `t` bounds `|θ|` -/
def errA (b : Box) (C : Cell) (t : ℕ) : ℕ :=
  up (2 *' C.rho *' b.a2) +' C.k0 +'
    up (t *' (up (2 *' C.rp *' b.a2) +' up (2 *' C.rho *' (b.a1 +' b.a2)) +'
      up (t *' (up (C.rp *' (b.a1 +' b.a2)) +' up (C.rho *' (b.a1 +' b.a2 +' C.Rp)) +' up (t *' (up (C.rp *' C.Rp)))))))
/-- the error of `G`: an error `d` of the point `y` changes `G` by at most `2 d |X + l|`, and `|X + l| ≤ 2 |y| + √G`; `g` bounds `G` -/
def errG (b : Box) (C : Cell) (t g : ℕ) : ℕ := (fun e => e +' up (b.eY *' (1879048192 +' 2 *' (g +' e)))) (errA b C t)

/-- the error of `G` for a lattice point of norm `N`: for `N ≤ 4` and small `r` the bound `|X + l| ≤ r + |l|` is better -/
def errN (b : Box) (C : Cell) (N t g : ℕ) : ℕ :=
  cond (Nat.ble N 4) ((fun k => cond (Nat.ble k 1879048192) ((fun e => e +' up (b.eY *' k)) (errA b C t)) (errG b C t g))
    (cond (Nat.beq N 0) 0 1073741824 +' 2 *' C.rp +' C.rho)) (errG b C t g)

/-! ### The table of cosines -/
/-- number of table angles in a turn -/
def NA : ℕ := 3072
/-- the unit of positions: `2 π / NA` at scale `2 ^ 40` -/
def STEP : ℕ := 2248839617
def TU : ℕ := NA *' STEP
/-- cosine and sine (plus `2 ^ 28`) of the table angle `a`, 30 bits each -/
def entry (tab a : ℕ) : ℕ := (tab >>' (60 *' (a %' NA))) %' 1152921504606846976
def cosR (e : ℕ) : ℕ := ((e %' 1073741824) +' neg 268435456) %' PM
def sinR (e : ℕ) : ℕ := ((e >>' 30) +' neg 268435456) %' PM

/-! ### Regular ends -/
/-- deviation of the end in units of position (`0`: refused), from the bound `tot` of `|G|` and the slope `v` before the deviation is subtracted -/
def devK (rl Rp tot v e : ℕ) : ℕ :=
  (fun d0 => (fun v' => (fun d => cond (Nat.ble d (2 *' d0) && Nat.ble 1 ((2 *' rl *' v') >>' 28)) (d *' 4096 +' e) 0) ((tot <<' 28) /' ((2 *' rl *' v') >>' 28) +' 1))
    (v -' ((Rp *' (2 *' d0)) >>' 28 +' 1))) ((tot <<' 28) /' ((2 *' rl *' v) >>' 28 +' 1) +' 1)
/-- `sg = 1`: end, `0`: start -/
def slope (b : Box) (C : Cell) (sg t V : ℕ) : ℕ :=
  (cond (Nat.beq sg 1) (lane V 0 -' c0) (c0 -' lane V 0)) >>' 28 -' (b.a1 +' b.a2 +' b.eY +' (C.Rp *' t) >>' 28 +' C.k0)
def endKaux (b : Box) (C : Cell) (N sg t g V : ℕ) : ℕ := devK C.rl C.Rp (g +' errN b C N t g) (slope b C sg t V) (t >>' 19 +' 2)
/-- `h`: 13 bits table angle, then the constant and the coefficients of `x, y, z`, 28 bits each, plus `2 ^ 27` -/
def fld (h k : ℕ) : ℕ := (h >>' k) %' 268435456
def h0 : ℕ := 134217728
/-- `θ` as a residue -/
def thP (h : ℕ) : ℕ := (fld h 13 +' fld h 41 <<' 1120 +' fld h 69 <<' 1280 +' fld h 97 <<' 1600) +' neg (h0 +' h0 <<' 1120 +' h0 <<' 1280 +' h0 <<' 1600)
def thT (h : ℕ) : ℕ := adist (fld h 13) h0 +' adist (fld h 41) h0 +' adist (fld h 69) h0 +' adist (fld h 97) h0
def endK (tab : ℕ) (b : Box) (C : Cell) (X J N sg h : ℕ) : ℕ :=
  (fun e => endKaux b C N sg (thT h) (absG (bias (gP b C X J N (cosR e) (sinR e) (thP h)))) (bias (gV b X J (cosR e) (sinR e)))) (entry tab (h %' 8192))

end SigmaFifteen.Num
