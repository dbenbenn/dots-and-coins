import Solutions.Sigma14.PartB0
/-! Part B3: the kernel checker of the triangle bound (definitions).  Explained in `fourteen/tri/README.md`. -/
namespace SigmaFourteen.PartB
noncomputable section
local infixl:65 " +' " => Nat.add
local infixl:65 " -' " => Nat.sub
local infixl:70 " *' " => Nat.mul
local infixl:70 " /' " => Nat.div
local infixl:75 " <<' " => Nat.shiftLeft
local infixl:75 " >>' " => Nat.shiftRight
local infixl:60 " &' " => Nat.land

def ite' (c : Bool) (a b : Nat) : Nat := @Bool.rec (fun _ => Nat) b a c
def and' (a b : Bool) : Bool := @Bool.rec (fun _ => Bool) false b a
def or' (a b : Bool) : Bool := @Bool.rec (fun _ => Bool) b true a
def nmax (a b : Nat) : Nat := @Bool.rec (fun _ => Nat) a b (Nat.ble a b)
def nmin (a b : Nat) : Nat := @Bool.rec (fun _ => Nat) b a (Nat.ble a b)
def absd (a b : Nat) : Nat := (a -' b) +' (b -' a)

/-- `2^128 - 1` -/
def M128 : Nat := nat_lit 0xffffffffffffffffffffffffffffffff
/-- bias of the value digits: `τ CM + β C2 = 2^50 (2^29 + 2^26) + 2^24 2^55` -/
def K0 : Nat := nat_lit 1284483683340543498125312
/-- `2^57 (34 τ + C2)` -/
def K1 : Nat := nat_lit 10709112270728081983844148679016448
/-- lanes added before a subtraction: `2^57` in each of the 35 lanes -/
def ZW : Nat := (nat_lit 144115188075855872) *' (((nat_lit 1) <<' (nat_lit 4480) -' (nat_lit 1)) /' M128)
/-- bias of slopes `2^44` -/
def LB : Nat := nat_lit 17592186044416

/-- bilinear combination at the center and the differences in the two directions -/
def comb2 (a a' Z : Nat) (k : Nat → Nat → Nat → Bool) (S1 S2 B1 B2 : Nat) : Bool :=
  k (a' *' S1 +' a *' S2) (S2 +' Z -' S1) (B2 +' Z -' B1)
def comb (W0 W1 W2 W3 Z a a' b b' : Nat) (k : Nat → Nat → Nat → Bool) : Bool :=
  comb2 a a' Z k (b' *' W0 +' b *' W2) (b' *' W1 +' b *' W3) (a' *' W0 +' a *' W1) (a' *' W2 +' a *' W3)

def dig (z s : Nat) : Nat := Nat.land (z >>' s) M128
/-- bound of the variation of a functional over the box -/
def var (zx zy zd Hx Hy hh s : Nat) : Nat :=
  absd (dig zx s) K1 *' Hx +' absd (dig zy s) K1 *' Hy +' absd (dig zd s) K1 *' hh

abbrev Out := Nat → Nat → Nat → Nat → Bool

/-- the outputs; `d (e⁺ - e⁻)` are the slopes of the angular part -/
def out (Hx Hy hh X Y N zx zy z0 xy rs d ep em fp fm pp pm wp wm : Nat) (k : Out) (DN : Nat) : Bool :=
  k ((nat_lit 156) *' (dig z0 (nat_lit 4352) +' rs) /' (N <<' (nat_lit 23)) +'
      ((nat_lit 156) *' (d *' pp) +' LB *' ((nat_lit 2) *' DN) -' (nat_lit 156) *' (d *' pm)) /' ((nat_lit 2) *' DN) +' (nat_lit 2))
    (((nat_lit 156) *' (dig zx (nat_lit 4352) *' (xy <<' (nat_lit 33)) +' d *' ep) +' LB *' DN -'
      (nat_lit 156) *' (K1 *' (xy <<' (nat_lit 33)) +' d *' em)) /' DN)
    (((nat_lit 156) *' (dig zy (nat_lit 4352) *' (xy <<' (nat_lit 33)) +' d *' fp) +' LB *' DN -'
      (nat_lit 156) *' (K1 *' (xy <<' (nat_lit 33)) +' d *' fm)) /' DN)
    (((nat_lit 156) *' (d *' wp) +' LB *' DN -' (nat_lit 156) *' (d *' wm)) /' DN)

/-- `d = |8 D'|`; the sign is given by the branch -/
def tay6 (Hx Hy hh X Y N zx zy zd z0 xy pq r1 r2 r th Z E cX cY Pp Pm W : Nat) (k : Out) (db b8 : Nat) : Bool :=
  (fun rs => @Bool.rec (fun _ => Bool)
    (out Hx Hy hh X Y N zx zy z0 xy (rs (b8 -' db)) (b8 -' db) cY E cX E Pm Pp (W <<' (nat_lit 30)) (nat_lit 0) k ((xy *' N) <<' (nat_lit 56)))
    (out Hx Hy hh X Y N zx zy z0 xy (rs (db -' b8)) (db -' b8) E cY E cX Pp Pm (nat_lit 0) (W <<' (nat_lit 30)) k ((xy *' N) <<' (nat_lit 56)))
    (Nat.ble b8 db))
  (fun d => absd (dig zd (nat_lit 4352)) K1 *' hh +'
    ((Z *' nmax (r1 *' th) (r2 *' ((nat_lit 16) -' th)) +'
      d *' (((nat_lit 2) *' r *' (Hx *' Y +' Hy *' X +' hh) +' (pq <<' (nat_lit 30))) /' ((nat_lit 2) *' xy) +' (nat_lit 1))) >>' (nat_lit 33)) +'
    (nat_lit 1) +' (N <<' (nat_lit 31)))
def tay5 (Hx Hy hh X Y N zx zy zd z0 xy pq r1 r2 r th E cX cY Pp Pm W : Nat) (k : Out) (Z : Nat) : Bool :=
  tay6 Hx Hy hh X Y N zx zy zd z0 xy pq r1 r2 r th Z E cX cY Pp Pm W k
    ((nat_lit 8) *' dig z0 (nat_lit 8832) +' Z *' th) ((nat_lit 8) *' (N *' K0 +' Z))
/-- the bound `Z` of the slope of the nonlinear part -/
def zc (a2 a3 u1 u2 u3 r K : Nat) : Nat :=
  ((a2 +' u2 +' ((a3 +' u3) *' r +' ((K *' (r *' r)) >>' (nat_lit 9))) /' (nat_lit 3221225472) +' (nat_lit 2)) *' r) >>' (nat_lit 31) +' (nat_lit 1) +' u1
def tay4 (Hx Hy hh X Y N zx zy zd z0 xy pq r1 r2 r th E cX cY Pp Pm W K : Nat) (k : Out) : Bool :=
  tay5 Hx Hy hh X Y N zx zy zd z0 xy pq r1 r2 r th E cX cY Pp Pm W k
    (zc (dig z0 (nat_lit 13312) -' N *' K0) (absd (dig z0 (nat_lit 17792)) (N *' K0)) (var zx zy zd Hx Hy hh (nat_lit 8832))
      (var zx zy zd Hx Hy hh (nat_lit 13312)) (var zx zy zd Hx Hy hh (nat_lit 17792)) r K)
def tay3 (Hx Hy hh X Y N KG KL zx zy zd z0 xy pq th E cX cY Pp Pm W sg : Nat) (k : Out) (r1 r2 r : Nat) : Bool :=
  tay4 Hx Hy hh X Y N zx zy zd z0 xy pq r1 r2 r th E cX cY Pp Pm W
    (@Bool.rec (fun _ => Nat) (N *' KG)
      (N *' KL *' Nat.land sg (nat_lit 0xffffffffffffffff))
      (Nat.ble r (Nat.land (sg >>' (nat_lit 64)) (nat_lit 0xffffffff)))) k
def tay2b (Hx Hy hh X Y N KG KL zx zy zd z0 xy pq th E cX cY Pp Pm W sg : Nat) (k : Out) (r1 r2 : Nat) : Bool :=
  tay3 Hx Hy hh X Y N KG KL zx zy zd z0 xy pq th E cX cY Pp Pm W sg k r1 r2 (nmax r1 r2)
def tay2 (Hx Hy hh X Y N KG KL zx zy zd z0 xy pq th E cX cY W sg cb : Nat) (k : Out) (S dn Pp Pm : Nat) : Bool :=
  @Bool.rec (fun _ => Bool) (tay2b Hx Hy hh X Y N KG KL zx zy zd z0 xy pq th E cX cY Pp Pm W sg k
      (nmin ((S +' Pm -' Pp) /' dn +' (nat_lit 1)) cb)
      (nmin ((S +' Pp -' Pm) /' dn +' (nat_lit 1)) ((nat_lit 2147483648) -' cb)))
    false (Nat.beq dn (nat_lit 0))
def tay1 (Hx Hy hh X Y N KG KL zx zy zd z0 th W Hw sg : Nat) (k : Out) (E cX cY cb xy pq : Nat) : Bool :=
  tay2 Hx Hy hh X Y N KG KL zx zy zd z0 xy pq th E cX cY W sg cb k
    ((nat_lit 2) *' (absd E cY *' Hx +' absd E cX *' Hy +' ((W *' Hw) <<' (nat_lit 30))) +' (pq <<' (nat_lit 30)))
    ((nat_lit 2) *' ((X -' Hx) *' (Y -' Hy)))
    (E *' (X +' Y))
    (((W *' W) <<' (nat_lit 30)) +' (nat_lit 2) *' cY *' X)
def tay0 (Hx Hy X Y N KG KL th W Hw sg : Nat) (k : Out) (cb zx zy zd z0 : Nat) : Bool :=
  tay1 Hx Hy (Hx *' Hy) X Y N KG KL zx zy zd z0 th W Hw sg k ((X +' Y) <<' (nat_lit 30)) (cb *' X) (cb *' Y) cb (X *' Y)
    ((Hx +' Hy) *' (Hx +' Hy) +' Hw *' Hw)
/-- the Taylor bound of one angle: sides at `X ± Hx`, `Y ± Hy` (doubled coordinates), opposite side `W ± Hw` -/
def tay (W0 W1 W2 W3 Wd KG KL a a' b b' N Hx Hy X Y th W Hw : Nat) (k : Out) (TV : Nat) : Bool :=
  comb W0 W1 W2 W3 ZW a a' b b' (fun Q0 Qx Qy =>
    tay0 Hx Hy X Y N KG KL th W Hw (TV >>' (nat_lit 18048)) k (Nat.land (TV >>' (nat_lit 17920)) M128)
      (Qx *' TV) (Qy *' TV) (Wd *' TV) (Q0 *' TV))

/-- bias lanes of the words of the caps (`2^60` in 21 lanes of 80 bits) -/
def ZR : Nat := (nat_lit 1152921504606846976) *' (((nat_lit 1) <<' (nat_lit 1680) -' (nat_lit 1)) /' (nat_lit 0xffffffffffffffffffff))
def dg80 (z s : Nat) : Nat := Nat.land (z >>' s) (nat_lit 0xffffffffffffffffffff)
/-- is the angle in the cap? -/
def capok (q xl xh yl yh wl wh : Nat) : Bool :=
  @Bool.rec (fun _ => Bool)
    (@Bool.rec (fun _ => Bool)
      (and' (Nat.ble q (nat_lit 20)) (Nat.ble (((xh +' yh) *' (xh +' yh)) <<' (q -' (nat_lit 11))) (((wl *' wl) <<' (q -' (nat_lit 11))) +' (nat_lit 2) *' (xl *' yl))))
      (Nat.ble ((wh *' wh) <<' (q -' (nat_lit 1)))
        ((((xl -' yh +' (yl -' xh)) *' (xl -' yh +' (yl -' xh))) <<' (q -' (nat_lit 1))) +' (nat_lit 2) *' (xl *' yl)))
      (Nat.ble q (nat_lit 10)))
    true (Nat.beq q (nat_lit 0))
def cap (R0 R1 R2 R3 Rd a a' b b' N Hx Hy q : Nat) (k : Out) : Bool :=
  comb R0 R1 R2 R3 ZR a a' b b' (fun Q0 Qx Qy =>
    k ((nat_lit 156) *' (dg80 Q0 ((nat_lit 80) *' q) +' absd (dg80 Rd ((nat_lit 80) *' q)) (nat_lit 1152921504606846976) *' (Hx *' Hy)) /' N +' (nat_lit 23887109848255430657))
      (((nat_lit 156) *' dg80 Qx ((nat_lit 80) *' q) +' LB *' N -' (nat_lit 179855754718668128256)) /' N)
      (((nat_lit 156) *' dg80 Qy ((nat_lit 80) *' q) +' LB *' N -' (nat_lit 179855754718668128256)) /' N)
      LB)

/-- the packed table of the cosines and Chebyshev values, row `g` (defined by the generator, passed as a function) -/
abbrev TabF := Nat → Nat
/-- one angle: a mode, the box and the continuation -/
abbrev PairF := Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Out → Bool

def pr2 (TG : TabF) (W0 W1 W2 W3 Wd KG KL R0 R1 R2 R3 Rd N : Nat) (h Hx Hy X Y W Hw : Nat) (k : Out) (a a' b b' : Nat) : Bool :=
  @Bool.rec (fun _ => Bool)
    (and' (capok (h >>' (nat_lit 1)) (X -' Hx) (X +' Hx) (Y -' Hy) (Y +' Hy) (W -' Hw) (W +' Hw))
      (cap R0 R1 R2 R3 Rd a a' b b' N Hx Hy (h >>' (nat_lit 1)) k))
    (and' (Nat.ble (h >>' (nat_lit 6)) (nat_lit 512)) (tay W0 W1 W2 W3 Wd KG KL a a' b b' N Hx Hy X Y (Nat.land (h >>' (nat_lit 1)) (nat_lit 31)) W Hw k (TG (h >>' (nat_lit 6)))))
    (Nat.beq (Nat.land h (nat_lit 1)) (nat_lit 1))
/-- `dx dy` are the doubled lengths of the node intervals; `a b` the doubled distances of the centers from the nodes -/
def pr (TG : TabF) (W0 W1 W2 W3 KG KL R0 R1 R2 R3 dx dy : Nat) : PairF := fun h a b Hx Hy X Y W Hw k =>
  pr2 TG W0 W1 W2 W3 (W0 +' W3 +' ZW -' (W1 +' W2)) KG KL R0 R1 R2 R3 (R0 +' R3 +' ZR -' (R1 +' R2)) (dx *' dy)
    h Hx Hy X Y W Hw k a (dx -' a) b (dy -' b)

/-- the total bias of a slope: `3 LB + 2^46` -/
def BL : Nat := nat_lit 123145302310912
/-- lanewise `v + 2 l P ≤ r + 2 BL P` in lanes of 72 bits; `o` has ones in the lanes -/
def lane2 (L R hi : Nat) : Bool := Nat.beq (Nat.land (R +' hi -' L) hi) hi
def lane (v P r l o : Nat) : Bool := lane2 (v +' ((nat_lit 2) *' l) *' P) (r *' o +' ((nat_lit 2) *' BL) *' P) (o <<' (nat_lit 71))

/-- the final inequality -/
def fin2 (KC v0 v1 v2 P0 P1 P2 o0 o1 o2 a0 a1 a2 X0 X12 HH lm r0 r1 r2 ct nz l0 l1 l2 : Nat) : Bool :=
  and' (Nat.blt (nat_lit 0) nz) (and' (Nat.blt (Nat.lor l0 (Nat.lor l1 l2)) (nat_lit 281474976710656)) (and'
    (Nat.blt (ct +' lm *' X12 +' (nat_lit 3) *' HH +' KC +' r0 +' r1 +' r2 +' BL *' (a0 +' a1 +' a2))
      (l0 *' a0 +' l1 *' a1 +' l2 *' a2 +' lm *' X0 +' (nat_lit 71661435600393732096)))
    (and' (lane v0 P0 r0 l0 o0) (and' (lane v1 P1 r1 l1 o1) (lane v2 P2 r2 l2 o2)))))
def fin (KC v0 v1 v2 P0 P1 P2 o0 o1 o2 a0 a1 a2 X0 X12 HH h lm : Nat)
    (c0 x0 y0 w0 c1 x1 y1 w1 c2 x2 y2 w2 : Nat) : Bool :=
  fin2 KC v0 v1 v2 P0 P1 P2 o0 o1 o2 a0 a1 a2 X0 X12 HH lm
    (Nat.land h (nat_lit 1180591620717411303423)) (Nat.land (h >>' (nat_lit 70)) (nat_lit 1180591620717411303423)) (Nat.land (h >>' (nat_lit 140)) (nat_lit 1180591620717411303423))
    (c0 +' c1 +' c2) (x0 *' y0 *' w0 *' (x1 *' y1 *' w1) *' (x2 *' y2 *' w2))
    ((w0 +' x1 +' x2 +' (nat_lit 70368744177664)) -' lm) (x0 +' w1 +' y2 +' (nat_lit 70368744177664) +' lm) (y0 +' y1 +' w2 +' (nat_lit 70368744177664) +' lm)

/-- a leaf.  Hint fields: three modes of 17 bits, three counts of 2 bits, `λ` (46 bits), three bounds of 70 bits. -/
def leaf3 (F0 F1 F2 : PairF) (KC v0 v1 v2 P0 P1 P2 o0 o1 o2 h a0 a1 a2 H0 H1 H2 X0 X1 X2 : Nat) : Bool :=
  F0 (Nat.land h (nat_lit 131071)) a1 a2 H1 H2 X1 X2 X0 H0 (fun c0 x0 y0 w0 =>
  F1 (Nat.land (h >>' (nat_lit 17)) (nat_lit 131071)) a0 a2 H0 H2 X0 X2 X1 H1 (fun c1 x1 y1 w1 =>
  F2 (Nat.land (h >>' (nat_lit 34)) (nat_lit 131071)) a0 a1 H0 H1 X0 X1 X2 H2 (fun c2 x2 y2 w2 =>
    fin KC v0 v1 v2 P0 P1 P2 o0 o1 o2 a0 a1 a2 X0 (X1 +' X2) (H0 +' H1 +' H2) (h >>' (nat_lit 103))
      (Nat.land (h >>' (nat_lit 57)) (nat_lit 70368744177663)) c0 x0 y0 w0 c1 x1 y1 w1 c2 x2 y2 w2)))
def leaf2 (F0 F1 F2 : PairF) (KC v0 v1 v2 P0 P1 P2 o0 o1 o2 m0 m1 m2 h qa0 qb0 qa1 qb1 qa2 qb2 : Nat) : Bool :=
  leaf3 F0 F1 F2 KC v0 v1 v2 P0 P1 P2 o0 o1 o2 h (qa0 +' qb0) (qa1 +' qb1) (qa2 +' qb2) (qb0 -' qa0) (qb1 -' qa1) (qb2 -' qa2)
    ((nat_lit 2) *' m0 +' (qa0 +' qb0)) ((nat_lit 2) *' m1 +' (qa1 +' qb1)) ((nat_lit 2) *' m2 +' (qa2 +' qb2))
/-- ones in the lanes: `ones n` for `2 n` lanes -/
def ones (n : Nat) : Nat := (((nat_lit 1) <<' ((nat_lit 144) *' n)) -' (nat_lit 1)) /' (nat_lit 4722366482869645213695)
/-- `n` pieces from the piece `z` on -/
def sub (v z n : Nat) : Nat := Nat.land (v >>' ((nat_lit 144) *' z)) (((nat_lit 1) <<' ((nat_lit 144) *' n)) -' (nat_lit 1))
def qlo (P : Nat) : Nat := Nat.land P (nat_lit 4722366482869645213695)
def qhi (P n : Nat) : Nat := P >>' ((nat_lit 144) *' n -' (nat_lit 72))

/-- the counts `(1,1,1)` and the permutations of `(2,1,0)` -/
def cntok (c : Nat) : Bool := Nat.beq (Nat.land ((nat_lit 77328548416) >>' c) (nat_lit 1)) (nat_lit 1)
def leaf1 (F0 F1 F2 : PairF) (KC S0 B0 S1 B1 S2 B2 m0 m1 m2 h z0 n0 z1 n1 z2 n2 P0 P1 P2 : Nat) : Bool :=
  and' (cntok (Nat.land (h >>' (nat_lit 51)) (nat_lit 63))) (leaf2 F0 F1 F2 KC (sub S0 z0 n0 +' Nat.land (h >>' (nat_lit 51)) (nat_lit 3) *' sub B0 z0 n0)
    (sub S1 z1 n1 +' Nat.land (h >>' (nat_lit 53)) (nat_lit 3) *' sub B1 z1 n1)
    (sub S2 z2 n2 +' Nat.land (h >>' (nat_lit 55)) (nat_lit 3) *' sub B2 z2 n2) P0 P1 P2 (ones n0) (ones n1) (ones n2) m0 m1 m2 h
    (qlo P0) (qhi P0 n0) (qlo P1) (qhi P1 n1) (qlo P2) (qhi P2 n2))
/-- no sorted triangle in the box -/
def empt (m0 m1 m2 n0 n1 n2 P0 P1 P2 : Nat) : Bool :=
  or' (Nat.ble (m0 +' qhi P0 n0) (m1 +' qlo P1)) (or' (Nat.ble (m1 +' qhi P1 n1) (m2 +' qlo P2))
    (Nat.ble (m1 +' qhi P1 n1 +' (m2 +' qhi P2 n2)) (m0 +' qlo P0)))
def pos (n : Nat) : Bool := Nat.blt (nat_lit 0) n
/-- cut the box -/
def cut (ih : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool) (z0 n0 z1 n1 z2 n2 tag h1 h2 o : Nat) : Bool :=
  @Bool.rec (fun _ => Bool)
    (@Bool.rec (fun _ => Bool)
      (and' (Nat.blt o n2) (and' (ih h1 z0 n0 z1 n1 z2 o) (ih h2 z0 n0 z1 n1 (z2 +' o) (n2 -' o))))
      (and' (Nat.blt o n1) (and' (ih h1 z0 n0 z1 o z2 n2) (ih h2 z0 n0 (z1 +' o) (n1 -' o) z2 n2)))
      (Nat.beq tag (nat_lit 2)))
    (and' (Nat.blt o n0) (and' (ih h1 z0 o z1 n1 z2 n2) (ih h2 (z0 +' o) (n0 -' o) z1 n1 z2 n2)))
    (Nat.beq tag (nat_lit 1))
def cut1 (ih : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool) (z0 n0 z1 n1 z2 n2 tag h len : Nat) : Bool :=
  cut ih z0 n0 z1 n1 z2 n2 tag (Nat.land (h >>' (nat_lit 41)) (((nat_lit 1) <<' len) -' (nat_lit 1))) (h >>' (nat_lit 41) >>' len)
    (Nat.land h (nat_lit 8191))
/-- the box is one of the boxes proved separately; `KT = k 2^78` -/
def asm (AS KT z0 n0 z1 n1 z2 n2 i : Nat) : Bool :=
  Nat.beq (Nat.land (AS >>' ((nat_lit 86) *' i)) (nat_lit 77371252455336267181195263))
    (KT +' z0 +' (n0 <<' (nat_lit 13)) +' (z1 <<' (nat_lit 26)) +' (n1 <<' (nat_lit 39)) +' (z2 <<' (nat_lit 52)) +' (n2 <<' (nat_lit 65)))
def node (F0 F1 F2 : PairF) (KC S0 B0 P0 m0 S1 B1 P1 m1 S2 B2 P2 m2 AS KT : Nat)
    (ih : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool) (h z0 n0 z1 n1 z2 n2 tag : Nat) : Bool :=
  @Bool.rec (fun _ => Bool)
    (@Bool.rec (fun _ => Bool)
      (@Bool.rec (fun _ => Bool) (asm AS KT z0 n0 z1 n1 z2 n2 h)
        (empt m0 m1 m2 n0 n1 n2 (sub P0 z0 n0) (sub P1 z1 n1) (sub P2 z2 n2)) (Nat.beq tag (nat_lit 4)))
      (cut1 ih z0 n0 z1 n1 z2 n2 tag h (Nat.land (h >>' (nat_lit 13)) (nat_lit 268435455)))
      (Nat.ble tag (nat_lit 3)))
    (leaf1 F0 F1 F2 KC S0 B0 S1 B1 S2 B2 m0 m1 m2 h z0 n0 z1 n1 z2 n2 (sub P0 z0 n0) (sub P1 z1 n1) (sub P2 z2 n2))
    (Nat.beq tag (nat_lit 0))
/-- the checker of one root: `n` is the depth allowed -/
def chk (F0 F1 F2 : PairF) (KC S0 B0 P0 m0 S1 B1 P1 m1 S2 B2 P2 m2 AS KT n : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool :=
  @Nat.rec (fun _ => Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool) (fun _ _ _ _ _ _ _ => false)
    (fun _ ih h z0 n0 z1 n1 z2 n2 =>
      node F0 F1 F2 KC S0 B0 P0 m0 S1 B1 P1 m1 S2 B2 P2 m2 AS KT ih (h >>' (nat_lit 3)) z0 n0 z1 n1 z2 n2 (Nat.land h (nat_lit 7))) n

def m4480 : Nat := (nat_lit 1) <<' (nat_lit 4480) -' (nat_lit 1)
def m1680 : Nat := (nat_lit 1) <<' (nat_lit 1680) -' (nat_lit 1)
/-- word of the pair of nodes `i, j` -/
def wd (WF : TabF) (i j : Nat) : Nat := Nat.land (WF i >>' ((nat_lit 4480) *' j)) m4480
def rw (RF : TabF) (i j : Nat) : Nat := RF i >>' ((nat_lit 1840) *' j)
def dn (NF : TabF) (i : Nat) : Nat := (nat_lit 2) *' (NF (i +' (nat_lit 1)) -' NF i)
/-- the pair of node intervals `i, j` -/
def prF (TG WF RF NF : TabF) (i j : Nat) : PairF :=
  pr TG (wd WF i j) (wd WF (i +' (nat_lit 1)) j) (wd WF i (j +' (nat_lit 1))) (wd WF (i +' (nat_lit 1)) (j +' (nat_lit 1)))
    (dg80 (rw RF i j) (nat_lit 1680)) (rw RF i j >>' (nat_lit 1760) &' (nat_lit 0xffffffffffffffffffff))
    (rw RF i j &' m1680) (rw RF (i +' (nat_lit 1)) j &' m1680) (rw RF i (j +' (nat_lit 1)) &' m1680) (rw RF (i +' (nat_lit 1)) (j +' (nat_lit 1)) &' m1680)
    (dn NF i) (dn NF j)
/-- the checker of the box `z0 n0 z1 n1 z2 n2` in the node intervals `i j k` -/
def box (TG WF RF NF SF BF PF : TabF) (KC AS i j k : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool :=
  chk (prF TG WF RF NF j k) (prF TG WF RF NF i k) (prF TG WF RF NF i j) KC (SF i) (BF i) (PF i) (NF i) (SF j) (BF j) (PF j) (NF j)
    (SF k) (BF k) (PF k) (NF k) AS (k <<' (nat_lit 78)) (nat_lit 64)
/-- the roots `(i, j, k)`, `k0 ≤ k ≤ j`, one hint each -/
def rowG (C : Nat → Nat → Bool) (j : Nat) (l : List Nat) : Nat → Bool :=
  @List.rec Nat (fun _ => Nat → Bool) (fun k => Nat.blt j k) (fun h _ ih k => and' (C k h) (ih (k +' (nat_lit 1)))) l
def row (TG WF RF NF CF SF BF PF : TabF) (KC AS i j k0 : Nat) (l : List Nat) : Bool :=
  and' (and' (Nat.ble k0 (j +' (nat_lit 1))) (or' (Nat.beq k0 (nat_lit 0)) (Nat.ble (NF (j +' (nat_lit 1)) +' NF k0) (NF i)))) (rowG (fun k h => box TG WF RF NF SF BF PF KC AS i j k h (nat_lit 0) (CF i) (nat_lit 0) (CF j) (nat_lit 0) (CF k)) j l k0)
/-- box number `t` of the word `AS` -/
def boxA (TG WF RF NF SF BF PF : TabF) (KC i j w h : Nat) : Bool :=
  box TG WF RF NF SF BF PF KC (nat_lit 0) i j (w >>' (nat_lit 78)) h (Nat.land w (nat_lit 8191)) (Nat.land (w >>' (nat_lit 13)) (nat_lit 8191))
    (Nat.land (w >>' (nat_lit 26)) (nat_lit 8191)) (Nat.land (w >>' (nat_lit 39)) (nat_lit 8191)) (Nat.land (w >>' (nat_lit 52)) (nat_lit 8191))
    (Nat.land (w >>' (nat_lit 65)) (nat_lit 8191))
/-- the boxes from number `t` on, one hint each -/
def boxG (C : Nat → Nat → Bool) (AS : Nat) (l : List Nat) : Nat → Bool :=
  @List.rec Nat (fun _ => Nat → Bool) (fun _ => true)
    (fun h _ ih t => and' (C (Nat.land (AS >>' ((nat_lit 86) *' t)) (nat_lit 77371252455336267181195263)) h) (ih (t +' (nat_lit 1)))) l
end
end SigmaFourteen.PartB
