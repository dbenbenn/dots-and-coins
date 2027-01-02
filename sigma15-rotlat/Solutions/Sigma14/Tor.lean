import Solutions.Sigma14.Chk
/-! Integer checker for affine upper bounds of the shortfall on boxes of positions. Every condition is tested at the corners of the box. -/
namespace SigmaFourteen.Check
noncomputable section
local infixl:65 " +' " => Nat.add
local infixl:65 " -' " => Nat.sub
local infixl:70 " *' " => Nat.mul
local infixl:70 " /' " => Nat.div
local infixl:75 " <<' " => Nat.shiftLeft
local infixl:75 " >>' " => Nat.shiftRight
def cnd (c : Bool) (a b : Nat) : Nat := @Bool.rec (fun _ => Nat) b a c
local notation "IF " c " THEN " a " ELSE " b => cnd c a b
def and2 (x y : Bool) : Bool := @Bool.rec (fun _ => Bool) false y x
local infixr:35 " &&' " => and2

/-- the box: its centre, the corners `+w1, +w2, -w1, -w2`, unit `2^-40`, biased by `B`; `M` the squared length of `w1` and of `w2`, unit `2^-80` -/
structure Bp where
  p0 : Nat
  q0 : Nat
  p1 : Nat
  q1 : Nat
  p2 : Nat
  q2 : Nat
  p3 : Nat
  q3 : Nat
  p4 : Nat
  q4 : Nat
  M : Nat

/-- squared length of a copy, unit `2^-80` -/
def nq (Zp Zq : Nat) : Nat := absd Zp ((nat_lit 2) *' B) *' absd Zp ((nat_lit 2) *' B) +' (nat_lit 3) *' (absd Zq ((nat_lit 2) *' B) *' absd Zq ((nat_lit 2) *' B))
/-- inner product with the direction `V`, unit `2^-49`, cut off at `0` -/
def ln (V Zp Zq : Nat) : Nat := ((nat_lit 512) *' Zp +' V *' Zq) -' ((nat_lit 2) *' B *' ((nat_lit 512) +' V))
def E60 : Nat := nat_lit 1152921504606846976

def and4 (x y z w : Bool) : Bool := and2 x (and2 y (and2 z w))
def nr1 (V m Zp Zq : Nat) : Bool := Nat.ble ((nat_lit 512) *' nq Zp Zq +' E60) ((nat_lit 2) *' m *' ln V Zp Zq)
def nr (b : Bp) (c : Cp) (V m : Nat) : Bool :=
  and4 (nr1 V m (b.p1 +' c.a) (b.q1 +' c.b)) (nr1 V m (b.p2 +' c.a) (b.q2 +' c.b)) (nr1 V m (b.p3 +' c.a) (b.q3 +' c.b)) (nr1 V m (b.p4 +' c.a) (b.q4 +' c.b))
def fr1 (M V m Zp Zq : Nat) : Bool := Nat.ble ((nat_lit 2) *' m *' ln V Zp Zq +' E60 +' (nat_lit 512) *' M) ((nat_lit 512) *' nq Zp Zq)
def fr (b : Bp) (c : Cp) (V m : Nat) : Bool :=
  and4 (fr1 b.M V m (b.p1 +' c.a) (b.q1 +' c.b)) (fr1 b.M V m (b.p2 +' c.a) (b.q2 +' c.b)) (fr1 b.M V m (b.p3 +' c.a) (b.q3 +' c.b)) (fr1 b.M V m (b.p4 +' c.a) (b.q4 +' c.b))

/-- a distance along the ray that the bisector of the copy does not cut -/
def sf2 (A L : Nat) : Nat := IF Nat.ble (nat_lit 1) L THEN A /' ((nat_lit 2) *' L) ELSE IF Nat.ble (nat_lit 1) A THEN B ELSE (nat_lit 0)
def sf1 (M V Zp Zq : Nat) : Nat := sf2 ((nat_lit 512) *' nq Zp Zq -' ((nat_lit 512) *' M +' E60)) (ln V Zp Zq)
def sf (b : Bp) (c : Cp) (V : Nat) : Nat :=
  nmin (nmin (sf1 b.M V (b.p1 +' c.a) (b.q1 +' c.b)) (sf1 b.M V (b.p2 +' c.a) (b.q2 +' c.b))) (nmin (sf1 b.M V (b.p3 +' c.a) (b.q3 +' c.b)) (sf1 b.M V (b.p4 +' c.a) (b.q4 +' c.b)))
def sfs (b : Bp) (V : Nat) (cs : List Cp) : Nat → Nat := @List.rec Cp (fun _ => Nat → Nat) (fun m => m) (fun c _ ih m => ih (nmin m (sf b c V))) cs

abbrev K3 := Nat → Nat → Nat → Nat → Nat
/-- tangent leaf, one value: `Ni`, `L1i`, `L2i` at the corner -/
def tG (N0 LL Ni : Nat) : Nat := (nat_lit 2) *' ((Ni +' N0) *' LL)
def tS (M N0 L1 L2 LL L1i L2i : Nat) : Nat := (nat_lit 2) *' (M *' LL) +' N0 *' (L1i *' L2 +' L2i *' L1) +' N0 *' LL
def tF (N0 LL X : Nat) : Nat := ((N0 *' X) <<' (nat_lit 18)) /' ((nat_lit 4) *' (LL *' LL))
def lT3 (M V1 V2 zz N0 L1 L2 LL h a0 a1 a2 N1 L11 L21 N2 L12 L22 : Nat) (k : K3) : Nat :=
  IF Nat.ble (tS M N0 L1 L2 LL L11 L21) (tG N0 LL N1) &&' Nat.ble (tS M N0 L1 L2 LL L12 L22) (tG N0 LL N2) THEN
    k h (a0 +' (V2 -' V1) *' (zz -' tF N0 LL (N0 *' LL))) (a1 +' (V2 -' V1) *' (zz -' tF N0 LL (tG N0 LL N1 -' tS M N0 L1 L2 LL L11 L21)))
      (a2 +' (V2 -' V1) *' (zz -' tF N0 LL (tG N0 LL N2 -' tS M N0 L1 L2 LL L12 L22))) ELSE BIG
def lT (b : Bp) (c : Cp) (V1 V2 z1 z2 h a0 a1 a2 : Nat) (k : K3) : Nat :=
  IF nr b c V1 z1 &&' nr b c V2 z2 THEN
    lT3 b.M V1 V2 (z1 *' z2) (nq (b.p0 +' c.a) (b.q0 +' c.b)) (ln V1 (b.p0 +' c.a) (b.q0 +' c.b)) (ln V2 (b.p0 +' c.a) (b.q0 +' c.b))
      (ln V1 (b.p0 +' c.a) (b.q0 +' c.b) *' ln V2 (b.p0 +' c.a) (b.q0 +' c.b)) h a0 a1 a2
      (nq (b.p1 +' c.a) (b.q1 +' c.b)) (ln V1 (b.p1 +' c.a) (b.q1 +' c.b)) (ln V2 (b.p1 +' c.a) (b.q1 +' c.b))
      (nq (b.p2 +' c.a) (b.q2 +' c.b)) (ln V1 (b.p2 +' c.a) (b.q2 +' c.b)) (ln V2 (b.p2 +' c.a) (b.q2 +' c.b)) k ELSE BIG

/-- half-plane leaf. `Ai` and `Bi`: the two parts of the sum of the two ray conditions at the point `i`, scale `2^120`; `Xi`, `Yi`: those of the difference -/
def hv (S g n B2 X Y : Nat) : Nat := (S *' (g *' ((X +' n) -' Y))) /' ((g +' n) *' ((nat_lit 2) *' B2))
def lH3 (V1 V2 S B2 A0 B0 A1 B1 A2 B2' h a0 a1 a2 g n : Nat) (k : K3) : Nat :=
  k h (a0 +' (V2 -' V1) *' hv S g n B2 A0 B0) (a1 +' (V2 -' V1) *' hv S g n B2 A1 B1) (a2 +' (V2 -' V1) *' hv S g n B2 A2 B2')
def max4 (a b c d : Nat) : Nat := nmax (nmax a b) (nmax c d)
def lH2 (V1 V2 S B2 A0 B0 A1 B1 A2 B2' A3 B3 A4 B4 h a0 a1 a2 : Nat) (k : K3) : Nat :=
  lH3 V1 V2 S B2 A0 B0 A1 B1 A2 B2' h a0 a1 a2 (max4 (A1 -' B1) (A2 -' B2') (A3 -' B3) (A4 -' B4)) (max4 (B1 -' A1) (B2' -' A2) (B3 -' A3) (B4 -' A4)) k
/-- the difference of the two conditions at a point, in two parts -/
def lH1 (V1 V2 S κ B2 A0 B0 A1 B1 A2 B2' A3 B3 A4 B4 h a0 a1 a2 : Nat) (k : K3) : Nat :=
  IF Nat.ble (nat_lit 1) B2 THEN
  lH2 V1 V2 S B2 (A0 +' (κ +' B2)) B0 (A1 +' (κ +' B2)) B1 (A2 +' (κ +' B2)) B2' (A3 +' (κ +' B2)) B3 (A4 +' (κ +' B2)) B4 h a0 a1 a2 k ELSE BIG
/-- `s2 N + L1` and `s1 N + L2`, the two parts of the difference -/
def dP (s N L : Nat) : Nat := N *' s +' (L <<' (nat_lit 72))
def lH0 (V1 V2 s1 s2 S h a0 a1 a2 N0 L1 L2 N1 L11 L21 N2 L12 L22 N3 L13 L23 N4 L14 L24 : Nat) (k : K3) : Nat :=
  IF and2 (and4 (Nat.ble (nat_lit 1) L11) (Nat.ble (nat_lit 1) L12) (Nat.ble (nat_lit 1) L13) (Nat.ble (nat_lit 1) L14))
    (and4 (Nat.ble (nat_lit 1) L21) (Nat.ble (nat_lit 1) L22) (Nat.ble (nat_lit 1) L23) (Nat.ble (nat_lit 1) L24)) THEN lH1 V1 V2 S
    (max4 (absd (dP s2 N1 L11 +' dP s1 N0 L2) (dP s1 N1 L21 +' dP s2 N0 L1)) (absd (dP s2 N2 L12 +' dP s1 N0 L2) (dP s1 N2 L22 +' dP s2 N0 L1))
      (absd (dP s2 N3 L13 +' dP s1 N0 L2) (dP s1 N3 L23 +' dP s2 N0 L1)) (absd (dP s2 N4 L14 +' dP s1 N0 L2) (dP s1 N4 L24 +' dP s2 N0 L1)))
    (absd (dP s2 N0 L1) (dP s1 N0 L2))
    (N0 *' (s1 +' s2)) ((L1 +' L2) <<' (nat_lit 72)) (N1 *' (s1 +' s2)) ((L11 +' L21) <<' (nat_lit 72)) (N2 *' (s1 +' s2)) ((L12 +' L22) <<' (nat_lit 72))
    (N3 *' (s1 +' s2)) ((L13 +' L23) <<' (nat_lit 72)) (N4 *' (s1 +' s2)) ((L14 +' L24) <<' (nat_lit 72)) h a0 a1 a2 k ELSE BIG
def lH (b : Bp) (c : Cp) (V1 V2 s1 s2 r2 z1 z2 h a0 a1 a2 : Nat) (k : K3) : Nat :=
  lH0 V1 V2 s1 s2 (nmax z1 z2 *' nmax z1 z2 -' r2 *' r2) h a0 a1 a2
    (nq (b.p0 +' c.a) (b.q0 +' c.b) +' b.M) (ln V1 (b.p0 +' c.a) (b.q0 +' c.b)) (ln V2 (b.p0 +' c.a) (b.q0 +' c.b))
    (nq (b.p1 +' c.a) (b.q1 +' c.b)) (ln V1 (b.p1 +' c.a) (b.q1 +' c.b)) (ln V2 (b.p1 +' c.a) (b.q1 +' c.b))
    (nq (b.p2 +' c.a) (b.q2 +' c.b)) (ln V1 (b.p2 +' c.a) (b.q2 +' c.b)) (ln V2 (b.p2 +' c.a) (b.q2 +' c.b))
    (nq (b.p3 +' c.a) (b.q3 +' c.b)) (ln V1 (b.p3 +' c.a) (b.q3 +' c.b)) (ln V2 (b.p3 +' c.a) (b.q3 +' c.b))
    (nq (b.p4 +' c.a) (b.q4 +' c.b)) (ln V1 (b.p4 +' c.a) (b.q4 +' c.b)) (ln V2 (b.p4 +' c.a) (b.q4 +' c.b)) k

/-- a constant bound -/
def lK (V1 V2 v h a0 a1 a2 : Nat) (k : K3) : Nat := k h (a0 +' (V2 -' V1) *' v) (a1 +' (V2 -' V1) *' v) (a2 +' (V2 -' V1) *' v)

abbrev Tv := List Cp → Vc → Nat → Nat → Nat → Nat → K3 → Nat
def hc (cs : List Cp) (k : Cp → Nat) : Nat := @List.rec Cp (fun _ => Nat) BIG (fun c _ _ => k c) cs
def h1 (cs : List Cp) (k : Cp → Nat) : Nat := @List.rec Cp (fun _ => Nat) BIG (fun c l _ => @List.rec Cp (fun _ => Nat) (k c) (fun _ _ _ => BIG) l) cs
def tV (ih : Tv) (cs : List Cp) (h a0 a1 a2 : Nat) (k : K3) (V1 V2 s1 s2 r1 r2 Vm : Nat) : Nat :=
  IF Nat.blt V1 Vm &&' Nat.blt Vm V2 THEN
    ih cs (mkVc V1 Vm s1 (fld SV (nat_lit 48) Vm) r1 (fld RV (nat_lit 48) Vm)) h a0 a1 a2 (fun h' b0 b1 b2 => ih cs (mkVc Vm V2 (fld SV (nat_lit 48) Vm) s2 (fld RV (nat_lit 48) Vm) r2) h' b0 b1 b2 k) ELSE BIG
/-- one node: 0 no shortfall, 1 constant chord, 2 half-plane, 3 tangent, 4 drop the first copy, 5 split the directions, 6 the whole shell, 7 rotate the list -/
def ts (b : Bp) (ih : Tv) (cs : List Cp) (vc : Vc) (h a0 a1 a2 : Nat) (k : K3) (V1 V2 s1 s2 r1 r2 z1 z2 t : Nat) : Nat :=
  IF Nat.ble t (nat_lit 3) THEN
    (IF Nat.ble t (nat_lit 1) THEN
      (IF Nat.beq t (nat_lit 0) THEN hc cs (fun c => IF nr b c V1 r1 &&' nr b c V2 r2 THEN k h a0 a1 a2 ELSE BIG) ELSE
        lK V1 V2 (z1 *' z2 -' sfs b V1 cs z1 *' sfs b V2 cs z2) h a0 a1 a2 k) ELSE
      (IF Nat.beq t (nat_lit 2) THEN hc cs (fun c => lH b c V1 V2 s1 s2 r2 z1 z2 h a0 a1 a2 k) ELSE h1 cs (fun c => lT b c V1 V2 z1 z2 h a0 a1 a2 k))) ELSE
    (IF Nat.ble t (nat_lit 5) THEN
      (IF Nat.beq t (nat_lit 4) THEN hc cs (fun c => IF fr b c V1 z1 &&' fr b c V2 z2 THEN ih (tl cs) vc h a0 a1 a2 k ELSE BIG) ELSE
        tV ih cs (h >>' (nat_lit 9)) a0 a1 a2 k V1 V2 s1 s2 r1 r2 (Nat.land h (nat_lit 511))) ELSE
      (IF Nat.beq t (nat_lit 6) THEN lK V1 V2 (z1 *' z2 -' r1 *' r2) h a0 a1 a2 k ELSE ih (rotl cs) vc h a0 a1 a2 k))
def tv (b : Bp) (n : Nat) : Tv :=
  @Nat.rec (fun _ => Tv) (fun _ _ _ _ _ _ _ => BIG) (fun _ ih cs vc h a0 a1 a2 k =>
    @Vc.rec (fun _ => Nat) (fun V1 V2 s1 s2 r1 r2 z1 z2 => ts b ih cs vc (h >>' (nat_lit 3)) a0 a1 a2 k V1 V2 s1 s2 r1 r2 z1 z2 (Nat.land h (nat_lit 7))) vc) n

/-- the copies near the sector -/
def lsb (P Q : Nat) : List Cp := lst (((nat_lit 32) *' U -' P) >>' (nat_lit 40)) (((nat_lit 32) *' U -' Q) >>' (nat_lit 40))
def sec (b : Bp) (h a0 a1 a2 : Nat) (k : K3) : Nat := tv b (nat_lit 60) (lsb b.p0 b.q0) vc0 h a0 a1 a2 k
def rP (P Q : Nat) : Nat := (P +' (nat_lit 3) *' Q -' (nat_lit 2) *' B) /' (nat_lit 2)
def rQ (P Q : Nat) : Nat := (Q +' (nat_lit 2) *' B -' P) /' (nat_lit 2)
def fQ (Q : Nat) : Nat := (nat_lit 2) *' B -' Q
def rotB (b : Bp) : Bp := ⟨rP b.p0 b.q0, rQ b.p0 b.q0, rP b.p1 b.q1, rQ b.p1 b.q1, rP b.p2 b.q2, rQ b.p2 b.q2, rP b.p3 b.q3, rQ b.p3 b.q3, rP b.p4 b.q4, rQ b.p4 b.q4, b.M⟩
def refB (b : Bp) : Bp := ⟨b.p0, fQ b.q0, b.p1, fQ b.q1, b.p2, fQ b.q2, b.p3, fQ b.q3, b.p4, fQ b.q4, b.M⟩
/-- the twelve sectors -/
def secs (n : Nat) : Bp → Nat → Nat → Nat → Nat → K3 → Nat :=
  @Nat.rec (fun _ => Bp → Nat → Nat → Nat → Nat → K3 → Nat) (fun _ h a0 a1 a2 k => k h a0 a1 a2)
    (fun _ ih b h a0 a1 a2 k => sec b h a0 a1 a2 (fun h a0 a1 a2 => sec (refB b) h a0 a1 a2 (fun h a0 a1 a2 => ih (rotB b) h a0 a1 a2 k))) n
def E16 : Nat := nat_lit 65536
/-- the entry `ta, tb1, tb2` (slopes biased by `2^19`) dominates at the four corners; `G = tb1 Hp`, `G' = tb2 Hq`, `F = 2^19 Hp`, `F' = 2^19 Hq` -/
def ent (T G G' F F' a0 a1 a2 : Nat) : Bool :=
  Nat.ble (a1 +' E16 +' ((F +' F') <<' (nat_lit 32))) (T +' ((G +' G') <<' (nat_lit 32))) &&'
  (Nat.ble (a2 +' E16 +' ((F +' G') <<' (nat_lit 32))) (T +' ((G +' F') <<' (nat_lit 32))) &&'
  (Nat.ble ((nat_lit 2) *' a0 +' E16 +' ((G +' G') <<' (nat_lit 32))) (T +' a1 +' ((F +' F') <<' (nat_lit 32))) &&'
  Nat.ble ((nat_lit 2) *' a0 +' E16 +' ((G +' F') <<' (nat_lit 32))) (T +' a2 +' ((F +' G') <<' (nat_lit 32)))))
/-- the box with centre `(p, q)` (unbiased) and half sides `Hp, Hq` -/
def mkB (p q Hp Hq : Nat) : Bp :=
  ⟨B +' p, B +' q, B +' p +' Hp, B +' q +' Hq, B +' p +' Hp, B +' q -' Hq, B +' p -' Hp, B +' q -' Hq, B +' p -' Hp, B +' q +' Hq, Hp *' Hp +' (nat_lit 3) *' (Hq *' Hq)⟩
/-- `1` if the entry `e` (`ta` in 24 bits, the slopes in 20 bits each) bounds the shortfall in the box -/
def cellOk (p q Hp Hq e h : Nat) : Bool :=
  Nat.beq (secs (nat_lit 6) (mkB p q Hp Hq) h (nat_lit 0) (nat_lit 0) (nat_lit 0) (fun _ a0 a1 a2 =>
    cnd (ent ((Nat.land e (nat_lit 16777215)) <<' (nat_lit 64)) (Nat.land (e >>' (nat_lit 24)) (nat_lit 1048575) *' Hp) ((e >>' (nat_lit 44)) *' Hq)
      (Hp <<' (nat_lit 19)) (Hq <<' (nat_lit 19)) a0 a1 a2) (nat_lit 1) (nat_lit 0))) (nat_lit 1)
end
end SigmaFourteen.Check
