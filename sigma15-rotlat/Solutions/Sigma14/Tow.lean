import Solutions.Sigma14.Tor
/-! Integer checker, moving cones: the ends of the cones are affine functions of the position in the box.
Units: positions `2^-40`, directions `2^-10` of `V`, lengths along a ray `2^-35`, squared lengths `2^-80`; `L = 2^19 p + l q` has the unit `2^-59`.
Affine forms are `c + a s + b t` with `|s| + |t| ≤ 1`. -/
namespace SigmaFourteen.Mov
open Check
noncomputable section

/-! ### Integers -/
def isb (m n : Nat) : Int := @Bool.rec (fun _ => Int) (Int.negSucc (Nat.pred (Nat.sub n m))) (Int.ofNat (Nat.sub m n)) (Nat.ble n m)
def ing (n : Nat) : Int := isb (nat_lit 0) n
def iad (a b : Int) : Int :=
  @Int.rec (fun _ => Int) (fun m => @Int.rec (fun _ => Int) (fun n => Int.ofNat (Nat.add m n)) (fun n => isb m (Nat.succ n)) b)
    (fun m => @Int.rec (fun _ => Int) (fun n => isb n (Nat.succ m)) (fun n => Int.negSucc (Nat.succ (Nat.add m n))) b) a
def inv (a : Int) : Int := @Int.rec (fun _ => Int) (fun m => ing m) (fun m => Int.ofNat (Nat.succ m)) a
def isu (a b : Int) : Int := iad a (inv b)
def imu (a b : Int) : Int :=
  @Int.rec (fun _ => Int) (fun m => @Int.rec (fun _ => Int) (fun n => Int.ofNat (Nat.mul m n)) (fun n => ing (Nat.mul m (Nat.succ n))) b)
    (fun m => @Int.rec (fun _ => Int) (fun n => ing (Nat.mul (Nat.succ m) n)) (fun n => Int.ofNat (Nat.mul (Nat.succ m) (Nat.succ n))) b) a
def iab (a : Int) : Int := @Int.rec (fun _ => Int) (fun m => Int.ofNat m) (fun m => Int.ofNat (Nat.succ m)) a
/-- `0 ≤ a` -/
def ipo (a : Int) : Bool := @Int.rec (fun _ => Bool) (fun _ => true) (fun _ => false) a
def ifI (c : Bool) (a b : Int) : Int := @Bool.rec (fun _ => Int) b a c
def imx (a b : Int) : Int := ifI (ipo (isu b a)) b a
def iNat (a : Int) : Nat := @Int.rec (fun _ => Nat) (fun m => m) (fun _ => nat_lit 0) a
/-- division by a positive number, towards zero -/
def idi (a d : Int) : Int := @Int.rec (fun _ => Int) (fun m => Int.ofNat (Nat.div m (iNat d))) (fun m => ing (Nat.div (Nat.succ m) (iNat d))) a
/-- goes on with the value of `a` -/
def fo (a : Int) (k : Int → Nat) : Nat :=
  @Int.rec (fun _ => Nat) (fun n => @Nat.rec (fun _ => Nat) (k (Int.ofNat (nat_lit 0))) (fun p _ => k (Int.ofNat (Nat.succ p))) n)
    (fun n => @Nat.rec (fun _ => Nat) (k (Int.negSucc (nat_lit 0))) (fun p _ => k (Int.negSucc (Nat.succ p))) n) a
def iff (c : Bool) (a b : Nat) : Nat := @Bool.rec (fun _ => Nat) b a c

/-! ### Affine forms -/
structure Af where
  c : Int
  a : Int
  b : Int
def fA (x : Af) (k : Af → Nat) : Nat := fo x.c fun c => fo x.a fun a => fo x.b fun b => k ⟨c, a, b⟩
def rad (x : Af) : Int := imx (iab x.a) (iab x.b)
def aad (x y : Af) : Af := ⟨iad x.c y.c, iad x.a y.a, iad x.b y.b⟩
def asu (x y : Af) : Af := ⟨isu x.c y.c, isu x.a y.a, isu x.b y.b⟩
def acs (c : Int) : Af := ⟨c, Int.ofNat (nat_lit 0), Int.ofNat (nat_lit 0)⟩
def pr (x y : Af) : Af := ⟨imu x.c y.c, iad (imu x.c y.a) (imu x.a y.c), iad (imu x.c y.b) (imu x.b y.c)⟩
/-- half the mixed coefficient of the product, rounded up -/
def qX (x y : Af) : Int := Int.ofNat (Nat.div (Nat.succ (iNat (iab (iad (imu x.a y.b) (imu x.b y.a))))) (nat_lit 2))
def qU (x y : Af) : Int := imx (imx (imu x.a y.a) (imu x.b y.b)) (qX x y)
def qD (x y : Af) : Int := imx (imx (inv (imu x.a y.a)) (inv (imu x.b y.b))) (qX x y)
/-- an upper and a lower bound on the box -/
def hiA (x : Af) : Int := iad x.c (rad x)
def loA (x : Af) : Int := isu x.c (rad x)

/-! ### Copies -/
/-- the two half sides, unit `2^-40` -/
structure Wx where
  p1 : Int
  q1 : Int
  p2 : Int
  q2 : Int
def cP (P a : Nat) : Int := isb (Nat.add P a) (Nat.mul (nat_lit 2) B)
def mkW (b : Bp) : Wx := ⟨isb b.p1 b.p0, isb b.q1 b.q0, isb b.p2 b.p0, isb b.q2 b.q0⟩
def T19 : Int := Int.ofNat (nat_lit 524288)
def T13 : Int := Int.ofNat (nat_lit 8192)
/-- `L = 2^19 p + l q`: affine part, and the bounds `-d ≤ . ≤ u` of the rest -/
def lnA (w : Wx) (p q : Int) (l : Af) : Af :=
  ⟨iad (imu T19 p) (imu l.c q), iad (iad (imu T19 w.p1) (imu l.c w.q1)) (imu q l.a), iad (iad (imu T19 w.p2) (imu l.c w.q2)) (imu q l.b)⟩
def qw (w : Wx) : Af := ⟨Int.ofNat (nat_lit 0), w.q1, w.q2⟩
/-- `2^13` times the squared length, without the square of the shift (at least 0) -/
def nnA (w : Wx) (p q : Int) : Af :=
  ⟨imu T13 (iad (imu p p) (imu (Int.ofNat (nat_lit 3)) (imu q q))),
   imu (Int.ofNat (nat_lit 16384)) (iad (imu p w.p1) (imu (Int.ofNat (nat_lit 3)) (imu q w.q1))),
   imu (Int.ofNat (nat_lit 16384)) (iad (imu p w.p2) (imu (Int.ofNat (nat_lit 3)) (imu q w.q2)))⟩
/-- how much `k` must be lowered so that `k L ≤ 2^13 N` on the box, and `L = N = 0` does not occur; goes on with it -/
def dl0 (N L k : Af) (u d : Int) (r : Int → Nat) : Nat :=
  iff (ipo (isu (Int.negSucc (nat_lit 0)) (iad (hiA L) u))) (r (Int.ofNat (nat_lit 0)))
    (fA (asu N (pr k L)) fun e => fo (isu (isu (loA e) (qU k L)) (imu (hiA k) u)) fun e =>
      iff (ipo (isu e (Int.ofNat (nat_lit 1)))) (r (Int.ofNat (nat_lit 0))) (fo (isu (loA L) d) fun l =>
        iff (ipo (isu l (Int.ofNat (nat_lit 1)))) (r (iad (idi (inv e) l) (Int.ofNat (nat_lit 1)))) BIG))
def dl (w : Wx) (l k : Af) (p q : Int) (r : Int → Nat) : Nat :=
  fA (lnA w p q l) fun L => fo (qU l (qw w)) fun u => fo (qD l (qw w)) fun d => dl0 (nnA w p q) L k u d r
/-- the largest amount for the listed copies -/
def dls (b : Bp) (w : Wx) (l k : Af) (cs : List Cp) : Int → (Int → Nat) → Nat :=
  @List.rec Cp (fun _ => Int → (Int → Nat) → Nat) (fun m r => r m)
    (fun c _ ih m r => dl w l k (cP b.p0 c.a) (cP b.q0 c.b) fun x => ih (imx m x) r) cs

/-! ### Intercepts and the unit circle -/
def C2 : Int := Int.ofNat (nat_lit 805306368)
def CC : Int := Int.ofNat (nat_lit 824633720832)
def zT (Vm : Nat) : Int := imu (iad (Int.ofNat (Nat.shiftRight (Nat.mul SC (fld SV (nat_lit 48) Vm)) (nat_lit 45))) (Int.ofNat (nat_lit 1))) C2
/-- upper bound of the intercept of the line that touches the cap in the direction `Vm`; `Vm = 0`: of the edge of the hexagon -/
def zet (l : Af) (Vm : Nat) (r : Af → Nat) : Nat :=
  iff (Nat.beq Vm (nat_lit 0)) (r (acs (Int.ofNat (nat_lit 34359738368))))
    (iff (Nat.ble Vm (nat_lit 512)) (fA ⟨iad C2 (imu l.c (Int.ofNat Vm)), imu (Int.ofNat Vm) l.a, imu (Int.ofNat Vm) l.b⟩ fun Q => fo (loA Q) fun ql => fo (zT Vm) fun T =>
      iff (ipo (isu ql (Int.ofNat (nat_lit 1)))) (fo (idi T Q.c) fun z =>
        fA ⟨z, inv (idi (imu z Q.a) Q.c), inv (idi (imu z Q.b) Q.c)⟩ fun Z => fo (isu T (isu (loA (pr Z Q)) (qD Z Q))) fun e =>
          iff (ipo (isu e (Int.ofNat (nat_lit 1)))) (fo (iad Z.c (iad (idi e ql) (Int.ofNat (nat_lit 1)))) fun c => r ⟨c, Z.a, Z.b⟩) (r Z)) BIG) BIG)
/-- `2^16 / sqrt (1 + V^2 / 786432)`, 16 bits each; any positive numbers would do -/
def RT : Nat := nat_lit 0xa7a3a7bba7d3a7eba803a81ba833a84ba863a87ba893a8aba8c3a8dca8f4a90ca924a93ca955a96da985a99da9b6a9cea9e6a9ffaa17aa30aa48aa60aa79aa91aaaaaac2aadbaaf3ab0cab24ab3dab56ab6eab87ab9fabb8abd1abe9ac02ac1bac34ac4cac65ac7eac97acafacc8ace1acfaad13ad2cad45ad5ead77ad90ada9adc2addbadf4ae0dae26ae3fae58ae71ae8aaea3aebcaed6aeefaf08af21af3aaf54af6daf86af9fafb9afd2afebb005b01eb038b051b06ab084b09db0b7b0d0b0eab103b11db136b150b16ab183b19db1b6b1d0b1eab203b21db237b250b26ab284b29eb2b7b2d1b2ebb305b31fb339b352b36cb386b3a0b3bab3d4b3eeb408b422b43cb456b470b48ab4a4b4beb4d8b4f2b50db527b541b55bb575b58fb5aab5c4b5deb5f8b613b62db647b662b67cb696b6b1b6cbb6e5b700b71ab735b74fb769b784b79eb7b9b7d3b7eeb808b823b83eb858b873b88db8a8b8c3b8ddb8f8b913b92db948b963b97eb998b9b3b9ceb9e9ba03ba1eba39ba54ba6fba8abaa4babfbadabaf5bb10bb2bbb46bb61bb7cbb97bbb2bbcdbbe8bc03bc1ebc39bc54bc6fbc8abca6bcc1bcdcbcf7bd12bd2dbd49bd64bd7fbd9abdb5bdd1bdecbe07be23be3ebe59be75be90beabbec7bee2befdbf19bf34bf50bf6bbf86bfa2bfbdbfd9bff4c010c02bc047c062c07ec099c0b5c0d1c0ecc108c123c13fc15bc176c192c1aec1c9c1e5c201c21cc238c254c26fc28bc2a7c2c3c2dec2fac316c332c34ec369c385c3a1c3bdc3d9c3f5c410c42cc448c464c480c49cc4b8c4d4c4f0c50cc528c544c560c57cc598c5b4c5d0c5ecc608c624c640c65cc678c694c6b0c6ccc6e8c704c720c73cc758c775c791c7adc7c9c7e5c801c81dc83ac856c872c88ec8aac8c6c8e3c8ffc91bc937c954c970c98cc9a8c9c5c9e1c9fdca19ca36ca52ca6eca8acaa7cac3cadfcafccb18cb34cb51cb6dcb89cba6cbc2cbdecbfbcc17cc33cc50cc6ccc88cca5ccc1ccdeccfacd16cd33cd4fcd6bcd88cda4cdc1cdddcdf9ce16ce32ce4fce6bce88cea4cec0ceddcef9cf16cf32cf4fcf6bcf87cfa4cfc0cfddcff9d016d032d04fd06bd087d0a4d0c0d0ddd0f9d116d132d14fd16bd187d1a4d1c0d1ddd1f9d216d232d24ed26bd287d2a4d2c0d2ddd2f9d316d332d34ed36bd387d3a4d3c0d3dcd3f9d415d432d44ed46ad487d4a3d4c0d4dcd4f8d515d531d54ed56ad586d5a3d5bfd5dbd5f8d614d630d64dd669d685d6a2d6bed6dad6f7d713d72fd74bd768d784d7a0d7bdd7d9d7f5d811d82dd84ad866d882d89ed8bbd8d7d8f3d90fd92bd947d964d980d99cd9b8d9d4d9f0da0cda28da44da60da7dda99dab5dad1daeddb09db25db41db5ddb79db95dbb0dbccdbe8dc04dc20dc3cdc58dc74dc90dcabdcc7dce3dcffdd1bdd36dd52dd6edd8adda5ddc1ddddddf9de14de30de4cde67de83de9edebaded6def1df0ddf28df44df5fdf7bdf96dfb2dfcddfe8e004e01fe03be056e071e08de0a8e0c3e0dee0fae115e130e14be166e182e19de1b8e1d3e1eee209e224e23fe25ae275e290e2abe2c6e2e1e2fce317e331e34ce367e382e39ce3b7e3d2e3ede407e422e43de457e472e48ce4a7e4c1e4dce4f6e511e52be545e560e57ae594e5afe5c9e5e3e5fde618e632e64ce666e680e69ae6b4e6cee6e8e702e71ce736e750e76ae783e79de7b7e7d1e7eae804e81ee837e851e86ae884e89de8b7e8d0e8eae903e91ce936e94fe968e981e99be9b4e9cde9e6e9ffea18ea31ea4aea63ea7cea95eaaeeac6eadfeaf8eb11eb29eb42eb5aeb73eb8beba4ebbcebd5ebedec06ec1eec36ec4eec67ec7fec97ecafecc7ecdfecf7ed0fed27ed3fed57ed6eed86ed9eedb5edcdede5edfcee14ee2bee43ee5aee71ee89eea0eeb7eeceeee6eefdef14ef2bef42ef59ef70ef86ef9defb4efcbefe1eff8f00ff025f03cf052f069f07ff095f0acf0c2f0d8f0eef104f11af130f146f15cf172f188f19ef1b3f1c9f1dff1f4f20af21ff235f24af260f275f28af29ff2b4f2caf2dff2f4f309f31df332f347f35cf371f385f39af3aef3c3f3d7f3ecf400f414f429f43df451f465f479f48df4a1f4b5f4c8f4dcf4f0f504f517f52bf53ef552f565f578f58cf59ff5b2f5c5f5d8f5ebf5fef611f624f636f649f65cf66ef681f693f6a6f6b8f6caf6dcf6eff701f713f725f737f749f75af76cf77ef78ff7a1f7b3f7c4f7d5f7e7f7f8f809f81af82bf83cf84df85ef86ff880f890f8a1f8b2f8c2f8d3f8e3f8f3f904f914f924f934f944f954f964f974f983f993f9a3f9b2f9c2f9d1f9e0f9f0f9fffa0efa1dfa2cfa3bfa4afa59fa67fa76fa85fa93faa2fab0fabefacdfadbfae9faf7fb05fb13fb21fb2efb3cfb4afb57fb65fb72fb80fb8dfb9afba7fbb4fbc1fbcefbdbfbe8fbf5fc01fc0efc1afc27fc33fc3ffc4bfc58fc64fc70fc7cfc87fc93fc9ffcaafcb6fcc1fccdfcd8fce3fceffcfafd05fd10fd1afd25fd30fd3bfd45fd50fd5afd64fd6ffd79fd83fd8dfd97fda1fdabfdb4fdbefdc8fdd1fddbfde4fdedfdf6fe00fe09fe12fe1afe23fe2cfe35fe3dfe46fe4efe56fe5ffe67fe6ffe77fe7ffe87fe8ffe96fe9efea5feadfeb4febcfec3fecafed1fed8fedffee6feecfef3fefaff00ff07ff0dff13ff19ff20ff26ff2cff31ff37ff3dff42ff48ff4dff53ff58ff5dff62ff68ff6cff71ff76ff7bff80ff84ff89ff8dff91ff95ff9aff9effa2ffa6ffa9ffadffb1ffb4ffb8ffbbffbfffc2ffc5ffc8ffcbffceffd1ffd4ffd6ffd9ffdbffdeffe0ffe2ffe4ffe7ffe9ffeaffecffeefff0fff1fff3fff4fff5fff7fff8fff9fffafffbfffcfffcfffdfffefffeffffffffffffffffffff
/-- affine lower bound of `x^(-1/2)`, `x = 1 + l^2 / CC`, from `x^(-1/2) ≥ (3 r - r^3 x) / 2` -/
def rho (l : Af) (r : Af → Nat) : Nat :=
  iff (Nat.blt (iNat (iab l.c)) (nat_lit 1048576)) (fo (Int.ofNat (fld RT (nat_lit 16) (Nat.shiftRight (iNat (iab l.c)) (nat_lit 10)))) fun x =>
    fo (imu x (imu x x)) fun t => fo (rad l) fun w => fo (imu t l.c) fun tl =>
      fA ⟨isu (isu (imu x (Int.ofNat (nat_lit 786432))) (idi (imu t (iad CC (iad (imu l.c l.c) (imu w w)))) (Int.ofNat (nat_lit 13510798882111488)))) (Int.ofNat (nat_lit 4)),
        inv (idi (imu tl l.a) (Int.ofNat (nat_lit 6755399441055744))), inv (idi (imu tl l.b) (Int.ofNat (nat_lit 6755399441055744)))⟩ r) BIG

/-- the copy cuts off the unit circle in the direction `l`: `rho L > 2^13 N` on the box; goes on -/
def dead (w : Wx) (l : Af) (M p q : Int) (r : Nat) : Nat :=
  rho l fun R => iff (ipo (loA R)) (fA (lnA w p q l) fun L => fA (asu (pr R L) (nnA w p q)) fun e =>
    iff (ipo (isu (isu (isu (loA e) (qD R L)) (imu (hiA R) (qD l (qw w)))) (iad (imu T13 M) (Int.ofNat (nat_lit 1))))) r BIG) BIG
/-- the `n`-th copy of a list -/
def nth (cs : List Cp) (r : Cp → Nat) : Nat → Nat :=
  @List.rec Cp (fun _ => Nat → Nat) (fun _ => BIG) (fun c _ ih n => @Nat.rec (fun _ => Nat) (r c) (fun p _ => ih p) n) cs

/-- goes on with `k` lowered by `e`, if it is not negative -/
def low (k : Af) (e : Int) (r : Af → Nat) : Nat := fo (isu k.c e) fun c => iff (ipo (isu c (rad k))) (r ⟨c, k.a, k.b⟩) BIG
/-- an affine lower bound of the distances to the bisectors, at most `z`; code 0: `z` itself, 1: the unit circle, `2 + j`: from the copy `j` -/
def kap (b : Bp) (w : Wx) (cs : List Cp) (l z : Af) (code : Nat) (r : Af → Nat) : Nat :=
  @Nat.rec (fun _ => Nat) (dls b w l z cs (Int.ofNat (nat_lit 0)) fun e => iff (ipo (inv e)) (low z (Int.ofNat (nat_lit 0)) r) BIG)
    (fun code' _ => @Nat.rec (fun _ => Nat) (rho l fun R => iff (ipo (loA (asu z R))) (low R (Int.ofNat (nat_lit 0)) r) BIG)
      (fun j _ => nth cs (fun c => fo (cP b.p0 c.a) fun p => fo (cP b.q0 c.b) fun q => fA (lnA w p q l) fun L => fA (nnA w p q) fun N =>
        iff (ipo (isu L.c (Int.ofNat (nat_lit 1)))) (fo (idi N.c L.c) fun k0 => fA ⟨k0, idi (isu N.a (imu k0 L.a)) L.c, idi (isu N.b (imu k0 L.b)) L.c⟩ fun k =>
          dls b w l k cs (imx (Int.ofNat (nat_lit 0)) (hiA (asu k z))) fun e => low k e r) BIG) j) code') code

def sam (a b : Bool) : Bool := @Bool.rec (fun _ => Bool) (@Bool.rec (fun _ => Bool) true false b) b a
/-- a cone (both ends with the unit circle, or none): an affine upper bound of `(l2 - l1) (z z' - k k')` for `l1 ≤ l2` is added to `T` -/
def cone (b : Bp) (w : Wx) (cs : List Cp) (l1 l2 : Af) (Vm k1 k2 : Nat) (T : Af) (r : Af → Nat) : Nat :=
  iff (sam (Nat.beq k1 (nat_lit 1)) (Nat.beq k2 (nat_lit 1))) (zet l1 Vm fun z1 => zet l2 Vm fun z2 => kap b w cs l1 z1 k1 fun x => kap b w cs l2 z2 k2 fun y =>
    fA (asu l2 l1) fun D => iff (ipo (hiA D)) (fA (asu (pr z1 z2) (pr x y)) fun d => fo (iad d.c (iad (qU z1 z2) (qD x y))) fun dc =>
      fA (pr D ⟨dc, d.a, d.b⟩) fun P => fA ⟨iad T.c (iad P.c (qU D ⟨dc, d.a, d.b⟩)), iad T.a P.a, iad T.b P.b⟩ r) (r T)) BIG

/-! ### Reading the hint -/
def fd (h i n : Nat) : Nat := Nat.land (Nat.shiftRight h i) n
def n10 : Nat := nat_lit 1023
def n4 : Nat := nat_lit 15
/-- an affine form of 57 bits -/
def rdA (h : Nat) : Af := ⟨isb (Nat.land h (nat_lit 2097151)) (nat_lit 1048576), isb (fd h (nat_lit 21) (nat_lit 262143)) (nat_lit 131072), isb (fd h (nat_lit 39) (nat_lit 262143)) (nat_lit 131072)⟩
def dirV (V : Nat) : Af := acs (Int.ofNat (Nat.mul (nat_lit 1024) V))
/-- a biased direction -/
def dirB (v : Nat) : Af := acs (isb (Nat.mul (nat_lit 1024) v) (nat_lit 262144))
/-- the zone between the fixed direction `f` and the end `l`: 1 far, `8 + j` dead by the copy `j` -/
def zone (b : Bp) (w : Wx) (cs : List Cp) (kd Vm : Nat) (f l : Af) (r : Nat) : Nat :=
  iff (Nat.ble (nat_lit 8) kd) (nth cs (fun c => fo (cP b.p0 c.a) fun p => fo (cP b.q0 c.b) fun q => dead w f (Int.ofNat b.M) p q (dead w l (Int.ofNat b.M) p q r)) (Nat.sub kd (nat_lit 8)))
    (zet f Vm fun x => zet l Vm fun y => kap b w cs f x (nat_lit 0) fun _ => kap b w cs l y (nat_lit 0) fun _ => r)

abbrev KT := Nat → Af → Nat
/-- the last cone, with the zone on the right (`Rk = 0`: none, the end is `V2`); `one`: the only cone, its ends may cross -/
def lastC (b : Bp) (w : Wx) (cs : List Cp) (V2 Rk Rv Rm : Nat) (one : Bool) (h : Nat) (l T : Af) (r : KT) : Nat :=
  let go (h' : Nat) (e : Af) : Nat := iff (Bool.or one (ipo (loA (asu e l)))) (cone b w cs l e (Nat.land h n10) (fd h (nat_lit 10) n4) (fd h (nat_lit 14) n4) T (r h')) BIG
  iff (Nat.beq Rk (nat_lit 0)) (go (Nat.shiftRight h (nat_lit 18)) (dirV V2))
    (fA (rdA (Nat.shiftRight h (nat_lit 18))) fun e => iff (Nat.ble (Nat.add V2 (nat_lit 256)) Rv) (zone b w cs Rk Rm (dirB Rv) e (go (Nat.shiftRight h (nat_lit 75)) e)) BIG)
/-- `n` cones, then the last one -/
def conesC (b : Bp) (w : Wx) (cs : List Cp) (V2 Rk Rv Rm : Nat) (n : Nat) : Bool → Nat → Af → Af → KT → Nat :=
  @Nat.rec (fun _ => Bool → Nat → Af → Af → KT → Nat) (lastC b w cs V2 Rk Rv Rm)
    (fun _ ih _ h l T r => fA (rdA (Nat.shiftRight h (nat_lit 18))) fun e => iff (ipo (loA (asu e l)))
      (cone b w cs l e (Nat.land h n10) (fd h (nat_lit 10) n4) (fd h (nat_lit 14) n4) T fun T' => ih false (Nat.shiftRight h (nat_lit 75)) e T' r) BIG) n
/-- a value of the chord above `max (0, .)`: `g (r + x) / (2 r)`, rounded up -/
def chd (g r x : Int) : Nat := Nat.succ (Nat.div (Nat.mul (iNat g) (iNat (iad r x))) (Nat.mul (nat_lit 2) (iNat r)))
/-- the value of the leaf goes to the accumulators -/
def fin (a0 a1 a2 : Nat) (k : K3) (h : Nat) (T : Af) : Nat :=
  fo (rad T) fun r => fo (iad T.c r) fun g => iff (ipo (inv g)) (k h a0 a1 a2)
    (iff (ipo (isu T.c r)) (k h (Nat.add a0 (iNat T.c)) (Nat.add a1 (iNat (iad T.c T.a))) (Nat.add a2 (iNat (iad T.c T.b))))
      (k h (Nat.add a0 (chd g r (Int.ofNat (nat_lit 0)))) (Nat.add a1 (chd g r T.a)) (Nat.add a2 (chd g r T.b))))
/-- the leaf: kinds of the zones (4 bits each), number of cones (3), zone on the left (direction 10, `Vm` 10, end 57), zone on the right (10, 10), cones -/
def lW (b : Bp) (cs : List Cp) (V1 V2 h a0 a1 a2 : Nat) (k : K3) : Nat :=
  let w := mkW b
  let Lk := Nat.land h n4
  let Rk := fd h (nat_lit 4) n4
  let n := Nat.pred (fd h (nat_lit 8) (nat_lit 7))
  let rest (h : Nat) (l : Af) : Nat :=
    iff (Nat.beq Rk (nat_lit 0)) (conesC b w cs V2 Rk (nat_lit 0) (nat_lit 0) n true h l (acs (Int.ofNat (nat_lit 0))) (fin a0 a1 a2 k))
      (conesC b w cs V2 Rk (Nat.land h n10) (fd h (nat_lit 10) n10) n true (Nat.shiftRight h (nat_lit 20)) l (acs (Int.ofNat (nat_lit 0))) (fin a0 a1 a2 k))
  iff (Nat.beq Lk (nat_lit 0)) (rest (Nat.shiftRight h (nat_lit 11)) (dirV V1))
    (fA (rdA (Nat.shiftRight h (nat_lit 31))) fun l => iff (Nat.ble (fd h (nat_lit 11) n10) (Nat.add V1 (nat_lit 256)))
      (zone b w cs Lk (fd h (nat_lit 21) n10) (dirB (fd h (nat_lit 11) n10)) l (rest (Nat.shiftRight h (nat_lit 88)) l)) BIG)

/-! ### The machine: as in `Check`, with the new leaf in place of the leaves 1, 2, 3 -/
def ts (b : Bp) (ih : Tv) (cs : List Cp) (vc : Vc) (h a0 a1 a2 : Nat) (k : K3) (V1 V2 s1 s2 r1 r2 z1 z2 t : Nat) : Nat :=
  iff (Nat.ble t (nat_lit 3)) (iff (Nat.beq t (nat_lit 0)) (hc cs (fun c => iff (and2 (nr b c V1 r1) (nr b c V2 r2)) (k h a0 a1 a2) BIG)) (lW b cs V1 V2 h a0 a1 a2 k))
    (iff (Nat.ble t (nat_lit 5)) (iff (Nat.beq t (nat_lit 4)) (hc cs (fun c => iff (and2 (fr b c V1 z1) (fr b c V2 z2)) (ih (tl cs) vc h a0 a1 a2 k) BIG))
        (tV ih cs (Nat.shiftRight h (nat_lit 9)) a0 a1 a2 k V1 V2 s1 s2 r1 r2 (Nat.land h (nat_lit 511))))
      (iff (Nat.beq t (nat_lit 6)) (lK V1 V2 (Nat.sub (Nat.mul z1 z2) (Nat.mul r1 r2)) h a0 a1 a2 k) (ih (rotl cs) vc h a0 a1 a2 k)))
def tv (b : Bp) (n : Nat) : Tv :=
  @Nat.rec (fun _ => Tv) (fun _ _ _ _ _ _ _ => BIG) (fun _ ih cs vc h a0 a1 a2 k =>
    @Vc.rec (fun _ => Nat) (fun V1 V2 s1 s2 r1 r2 z1 z2 => ts b ih cs vc (Nat.shiftRight h (nat_lit 3)) a0 a1 a2 k V1 V2 s1 s2 r1 r2 z1 z2 (Nat.land h (nat_lit 7))) vc) n
def sec (b : Bp) (h a0 a1 a2 : Nat) (k : K3) : Nat := tv b (nat_lit 60) (lsb b.p0 b.q0) vc0 h a0 a1 a2 k
def secs (n : Nat) : Bp → Nat → Nat → Nat → Nat → K3 → Nat :=
  @Nat.rec (fun _ => Bp → Nat → Nat → Nat → Nat → K3 → Nat) (fun _ h a0 a1 a2 k => k h a0 a1 a2)
    (fun _ ih b h a0 a1 a2 k => sec b h a0 a1 a2 (fun h a0 a1 a2 => sec (refB b) h a0 a1 a2 (fun h a0 a1 a2 => ih (rotB b) h a0 a1 a2 k))) n
def cellOk (p q Hp Hq e h : Nat) : Bool :=
  Nat.beq (secs (nat_lit 6) (mkB p q Hp Hq) h (nat_lit 0) (nat_lit 0) (nat_lit 0) (fun _ a0 a1 a2 =>
    cnd (ent (Nat.shiftLeft (Nat.land e (nat_lit 16777215)) (nat_lit 64)) (Nat.mul (Nat.land (Nat.shiftRight e (nat_lit 24)) (nat_lit 1048575)) Hp) (Nat.mul (Nat.shiftRight e (nat_lit 44)) Hq)
      (Nat.shiftLeft Hp (nat_lit 19)) (Nat.shiftLeft Hq (nat_lit 19)) a0 a1 a2) (nat_lit 1) (nat_lit 0))) (nat_lit 1)
end
end SigmaFourteen.Mov
