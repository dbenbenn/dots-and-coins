/-!
# The compiled checker for pairs: definitions (`lean/PAIRBOUND.md`)
No Mathlib: this module is compiled to machine code, `native_decide` runs it.
Soundness: `PrNtt` (transform), `PrStr` (strings), `PrPair` (pairs).
-/
set_option autoImplicit false
namespace SigmaFifteen.Pr

/-! ### Loops -/
/-- array of `f 0, …, f (n - 1)` -/
@[specialize] def tabGo {α : Type} (f : Nat → α) : Nat → Nat → Array α → Array α
  | 0, _, a => a
  | k + 1, i, a => tabGo f k (i + 1) (a.push (f i))
@[inline] def tab {α : Type} (n : Nat) (f : Nat → α) : Array α := tabGo f n 0 (Array.mkEmpty n)
@[specialize] def allGo (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | k + 1, i => f i && allGo f k (i + 1)
/-- `f i` for all `i < n` -/
@[inline] def allLt (n : Nat) (f : Nat → Bool) : Bool := allGo f n 0
@[specialize] def sumGo (f : Nat → Int) : Nat → Nat → Int → Int
  | 0, _, s => s
  | k + 1, i, s => sumGo f k (i + 1) (s + f i)
/-- `∑ i < n, f i` -/
@[inline] def sumLt (n : Nat) (f : Nat → Int) : Int := sumGo f n 0 0
@[specialize] def maxGo (f : Nat → Int) : Nat → Nat → Int → Int
  | 0, _, s => s
  | k + 1, i, s => maxGo f k (i + 1) (max s (f i))
/-- maximum of `s` and `f i`, `i < n` -/
@[inline] def maxLt (n : Nat) (f : Nat → Int) (s : Int) : Int := maxGo f n 0 s
@[inline] def gi (a : Array Int) (i : Nat) : Int := a.getD i 0
@[inline] def iabs (x : Int) : Int := (x.natAbs : Int)

/-! ### Transform modulo two primes, block `b` of a step has one twiddle `z[b]` -/
@[inline] def at' (a : Array UInt32) (i : Nat) : UInt64 := (a.getD i 0).toUInt64
@[inline] def redA (x : UInt64) : UInt32 := (x % 3221225473).toUInt32
@[inline] def redB (x : UInt64) : UInt32 := (x % 3489660929).toUInt32
@[specialize] def stepF (red : UInt64 → UInt32) (P : UInt64) (n l : Nat) (z a : Array UInt32) : Array UInt32 :=
  tab n fun i => if i / l % 2 = 0 then red (at' a i + at' z (i / l / 2) * at' a (i + l)) else red (at' a (i - l) + (red (at' z (i / l / 2) * (P - at' a i))).toUInt64)
@[specialize] def stepI (red : UInt64 → UInt32) (P : UInt64) (n l : Nat) (y a : Array UInt32) : Array UInt32 :=
  tab n fun i => if i / l % 2 = 0 then red (at' a i + at' a (i + l)) else red (at' y (i / l / 2) * (red (at' a (i - l) + (P - at' a i))).toUInt64)
/-- steps `l = 2 ^ (k - 1), …, 1` -/
@[specialize] def fwd (red : UInt64 → UInt32) (P : UInt64) (n : Nat) (z : Array UInt32) : Nat → Array UInt32 → Array UInt32
  | 0, a => a
  | k + 1, a => fwd red P n z k (stepF red P n (2 ^ k) z a)
@[specialize] def bwd (red : UInt64 → UInt32) (P : UInt64) (n : Nat) (y : Array UInt32) : Nat → Array UInt32 → Array UInt32
  | 0, a => a
  | k + 1, a => stepI red P n (2 ^ k) y (bwd red P n y k a)

/-! the same with shifts instead of divisions -/
@[specialize] def stepFS (red : UInt64 → UInt32) (P : UInt64) (n k : Nat) (z a : Array UInt32) : Array UInt32 :=
  let l := 2 ^ k; let k1 := k + 1
  tab n fun i => if i >>> k &&& 1 = 0 then red (at' a i + at' z (i >>> k1) * at' a (i + l)) else red (at' a (i - l) + (red (at' z (i >>> k1) * (P - at' a i))).toUInt64)
@[specialize] def stepIS (red : UInt64 → UInt32) (P : UInt64) (n k : Nat) (y a : Array UInt32) : Array UInt32 :=
  let l := 2 ^ k; let k1 := k + 1
  tab n fun i => if i >>> k &&& 1 = 0 then red (at' a i + at' a (i + l)) else red (at' y (i >>> k1) * (red (at' a (i - l) + (P - at' a i))).toUInt64)
@[specialize] def fwdS (red : UInt64 → UInt32) (P : UInt64) (n : Nat) (z : Array UInt32) : Nat → Array UInt32 → Array UInt32
  | 0, a => a
  | k + 1, a => fwdS red P n z k (stepFS red P n k z a)
@[specialize] def bwdS (red : UInt64 → UInt32) (P : UInt64) (n : Nat) (y : Array UInt32) : Nat → Array UInt32 → Array UInt32
  | 0, a => a
  | k + 1, a => stepIS red P n k y (bwdS red P n y k a)
theorem stepF_eqS (red : UInt64 → UInt32) (P : UInt64) (n k : Nat) (z a : Array UInt32) : stepF red P n (2 ^ k) z a = stepFS red P n k z a := by
  unfold stepF stepFS; simp only [← Nat.shiftRight_eq_div_pow, Nat.shiftRight_succ, Nat.and_one_is_mod]
theorem stepI_eqS (red : UInt64 → UInt32) (P : UInt64) (n k : Nat) (y a : Array UInt32) : stepI red P n (2 ^ k) y a = stepIS red P n k y a := by
  unfold stepI stepIS; simp only [← Nat.shiftRight_eq_div_pow, Nat.shiftRight_succ, Nat.and_one_is_mod]
@[csimp] theorem fwd_eqS : @fwd = @fwdS := by
  funext red P n z k; induction k with
  | zero => rfl
  | succ k ih => funext a; rw [fwd, fwdS, ih, stepF_eqS]
@[csimp] theorem bwd_eqS : @bwd = @bwdS := by
  funext red P n y k; induction k with
  | zero => rfl
  | succ k ih => funext a; rw [bwd, bwdS, ih, stepI_eqS]

def powGo (p : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, r => r
  | f + 1, b, e, r => if e = 0 then r else powGo p f (b * b % p) (e / 2) (if e % 2 = 1 then r * b % p else r)
def powm (p a e : Nat) : Nat := powGo p 64 (a % p) e 1
def brev : Nat → Nat → Nat → Nat
  | 0, _, r => r
  | k + 1, i, r => brev k (i / 2) (2 * r + i % 2)
/-- twiddles in bit-reversed order; only what `PlanOK` checks matters -/
def twid (p g k : Nat) (s : Bool) : Array UInt32 :=
  let n := 2 ^ k; let w := powm p g ((p - 1) / n); let w := if s then powm p w (n - 1) else w
  tab (n / 2) fun i => (powm p w (brev (k - 1) i 0)).toUInt32
/-- length `2 ^ k`, twiddles and their inverses, inverses of the length -/
structure Plan where
  k : Nat
  zA : Array UInt32
  yA : Array UInt32
  zB : Array UInt32
  yB : Array UInt32
  niA : UInt64
  niB : UInt64
def pA : Nat := 3221225473
def pB : Nat := 3489660929
def mkPlan (k : Nat) : Plan :=
  ⟨k, twid pA 5 k false, twid pA 5 k true, twid pB 3 k false, twid pB 3 k true, (powm pA (2 ^ k) (pA - 2)).toUInt64, (powm pB (2 ^ k) (pB - 2)).toUInt64⟩
/-- `z 0 = 1`, `z (2 b) ^ 2 = z b`, `z (2 b + 1) ^ 2 = - z b`, `y b * z b = 1` -/
def twOK (p h : Nat) (z y : Array UInt32) : Bool :=
  Nat.beq ((z.getD 0 0).toNat % p) 1 && allLt h fun b =>
    let u := (z.getD b 0).toNat; let c := (z.getD (b / 2) 0).toNat
    Nat.beq (u * (y.getD b 0).toNat % p) 1 && (Nat.beq b 0 || (if b % 2 = 0 then Nat.beq (u * u % p) (c % p) else Nat.beq ((u * u + c) % p) 0))
def Plan.ok (P : Plan) : Bool :=
  twOK pA (2 ^ P.k / 2) P.zA P.yA && twOK pB (2 ^ P.k / 2) P.zB P.yB && Nat.beq (P.niA.toNat * 2 ^ P.k % pA) 1 && Nat.beq (P.niB.toNat * 2 ^ P.k % pB) 1 && decide (P.niA < 4294967296) && decide (P.niB < 4294967296)

/-- a string modulo both primes, transformed -/
structure Sp where
  a : Array UInt32
  b : Array UInt32
@[inline] def resid (p : Nat) (x : Int) : UInt32 := (x % (p : Int)).toNat.toUInt32
/-- transform of `f 0, …, f (n - 1)` -/
@[specialize] def spec (P : Plan) (f : Nat → Int) : Sp :=
  let n := 2 ^ P.k
  ⟨fwd redA 3221225473 n P.zA P.k (tab n fun i => resid pA (f i)), fwd redB 3489660929 n P.zB P.k (tab n fun i => resid pB (f i))⟩
/-- `x` with `x = u mod pA`, `x = v mod pB`, between `- pA pB / 2` and `pA pB / 2`; `cv` inverse of `pB` modulo `pA` -/
def crt (cv : UInt64) (u v : UInt32) : Int :=
  let d := redA (u.toUInt64 + (6442450946 - v.toUInt64))
  let r := v.toUInt64 + 3489660929 * (redA (d.toUInt64 * cv)).toUInt64
  if r < 5620492338313822209 then (r.toNat : Int) else (r.toNat : Int) - 11240984676627644417
def cvA : UInt64 := (powm pA pB (pA - 2)).toUInt64
/-- back from the transform -/
def Sp.back (P : Plan) (cv : UInt64) (s : Sp) : Array Int :=
  let n := 2 ^ P.k
  let a := bwd redA 3221225473 n P.yA P.k s.a; let b := bwd redB 3489660929 n P.yB P.k s.b
  tab n fun i => crt cv (redA (at' a i * P.niA)) (redB (at' b i * P.niB))

/-! ### Sums of products -/
@[specialize] def ma (red : UInt64 → UInt32) (n : Nat) (t x y : Array UInt32) : Array UInt32 := tab n fun i => red (at' t i + at' x i * at' y i)
@[specialize] def ma2 (red : UInt64 → UInt32) (n : Nat) (t x y x1 y1 : Array UInt32) : Array UInt32 :=
  tab n fun i => red ((red (at' t i + at' x i * at' y i)).toUInt64 + at' x1 i * at' y1 i)
@[specialize] def ma4 (red : UInt64 → UInt32) (n : Nat) (t x y x1 y1 x2 y2 x3 y3 : Array UInt32) : Array UInt32 :=
  tab n fun i => red ((red ((red ((red (at' t i + at' x i * at' y i)).toUInt64 + at' x1 i * at' y1 i)).toUInt64 + at' x2 i * at' y2 i)).toUInt64 + at' x3 i * at' y3 i)
@[specialize] def adU (red : UInt64 → UInt32) (n : Nat) (s t : Array UInt32) : Array UInt32 := tab n fun i => red (at' s i + at' t i)
/-- `t + x y` -/
def Sp.ma (n : Nat) (t x y : Sp) : Sp := ⟨Pr.ma redA n t.a x.a y.a, Pr.ma redB n t.b x.b y.b⟩
def Sp.ma2 (n : Nat) (t x y x1 y1 : Sp) : Sp := ⟨Pr.ma2 redA n t.a x.a y.a x1.a y1.a, Pr.ma2 redB n t.b x.b y.b x1.b y1.b⟩
def Sp.ma4 (n : Nat) (t x y x1 y1 x2 y2 x3 y3 : Sp) : Sp := ⟨Pr.ma4 redA n t.a x.a y.a x1.a y1.a x2.a y2.a x3.a y3.a, Pr.ma4 redB n t.b x.b y.b x1.b y1.b x2.b y2.b x3.b y3.b⟩
def Sp.add (n : Nat) (s t : Sp) : Sp := ⟨adU redA n s.a t.a, adU redB n s.b t.b⟩
def Sp.zero (n : Nat) : Sp := ⟨tab n fun _ => 0, tab n fun _ => 0⟩

/-! ### Strings and jobs -/
/-- the strings of a bin and kind on a cell of distances, unit `1 / U`; see `PAIRBOUND.md`, 1. For `D + t N` only `w`, `wt`. -/
structure Str where
  m0 : Array Int
  m1 : Array Int
  dl : Array Int
  rs : Array Int
  up : Array Int
  st : Array Int
  ec : Array Int
  eh : Array Int
  u : Array Int
  g : Array Int
  w : Array Int
  wt : Array Int
def Str.zero : Str := ⟨#[], #[], #[], #[], #[], #[], #[], #[], #[], #[], #[], #[]⟩
/-- a bin: coefficients of the four products, `A` and `t = tn / 1024` of the diagonal form, places of the strings of `D`, `N`, `D + t N` in the lists of the first cell and of the second (with a prime) -/
structure Bin where
  i : Nat × Nat
  cDD : Int
  cDN : Int
  cND : Int
  cNN : Int
  A : Nat
  tn : Nat
  sD : Nat
  sN : Nat
  sE : Nat
  sD' : Nat
  sN' : Nat
  sE' : Nat
/-- smallest integer that is at least `|c - A t ^ j|`, `t ^ j = a / b` -/
def covW (c : Int) (A a b : Nat) : Int := (iabs (c * b - A * a) + (b - 1)) / b
/-- one string of the first partner with a mixture of two strings of the second: place of the first; twice coefficient, factor of the covariance, place -/
structure Job where
  x : Nat
  c1 : Int
  v1 : Int
  y1 : Nat
  c2 : Int
  v2 : Int
  y2 : Nat
def Job.nz (j : Job) : Bool := !(j.c1 == 0 && j.v1 == 0 && j.c2 == 0 && j.v2 == 0)
def Bin.jobs (b : Bin) : List Job :=
  [⟨b.sD, b.cDD, covW b.cDD b.A 1 1, b.sD', b.cDN, covW b.cDN b.A b.tn 1024, b.sN'⟩,
   ⟨b.sN, b.cND, covW b.cND b.A b.tn 1024, b.sD', b.cNN, covW b.cNN b.A (b.tn * b.tn) 1048576, b.sN'⟩,
   ⟨b.sE, 0, b.A, b.sE', 0, 0, b.sE'⟩]
def jobs (L : List Bin) : List Job := (L.flatMap Bin.jobs).filter Job.nz

/-- the mixture that a string of the first partner meets -/
structure Mix where
  y0 : Array Int
  y1 : Array Int
  ys : Array Int
  g : Array Int
  dl : Array Int
  u : Array Int
  rs : Array Int
  eh : Array Int
  w : Array Int
def mix (n : Nat) (j : Job) (Y Z : Str) : Mix :=
  let a := iabs j.c1; let b := iabs j.c2
  ⟨tab n fun i => -(j.c1 * gi Y.m0 i + j.c2 * gi Z.m0 i), tab n fun i => -(j.c1 * gi Y.m1 i + j.c2 * gi Z.m1 i),
    tab n fun i => -(j.c1 * (gi Y.ec ((i + 1) % n) - gi Y.ec i) + j.c2 * (gi Z.ec ((i + 1) % n) - gi Z.ec i)),
    tab n fun i => a * gi Y.g i + b * gi Z.g i, tab n fun i => a * gi Y.dl i + b * gi Z.dl i, tab n fun i => a * gi Y.u i + b * gi Z.u i, tab n fun i => a * gi Y.rs i + b * gi Z.rs i,
    tab n fun i => a * gi Y.eh ((i + 1) % n) + b * gi Z.eh ((i + 1) % n), tab n fun i => j.v1 * gi Y.wt i + j.v2 * gi Z.wt i⟩

/-- transforms of the first partner's strings (reversed) -/
structure XS where
  m0 : Sp
  m1 : Sp
  dl : Sp
  st : Sp
  rs : Sp
  up : Sp
  w : Sp
structure YS where
  y0 : Sp
  y1 : Sp
  ys : Sp
  g : Sp
  dl : Sp
  u : Sp
  rs : Sp
  eh : Sp
  w : Sp
/-- the transform of zero, empty -/
def Sp.nil : Sp := ⟨#[], #[]⟩
def zeroA (a : Array Int) : Bool := a.all fun x => decide (x = 0)
def specR (P : Plan) (a : Array Int) : Sp := if zeroA a then Sp.nil else let n := 2 ^ P.k; spec P fun i => gi a ((n - i) % n)
def specF (P : Plan) (a : Array Int) : Sp := if zeroA a then Sp.nil else spec P (gi a)
def Str.xs (P : Plan) (s : Str) : XS := ⟨specR P s.m0, specR P s.m1, specR P s.dl, specR P s.st, specR P s.rs, specR P s.up, specR P s.w⟩
def Mix.ys' (P : Plan) (m : Mix) : YS := ⟨specF P m.y0, specF P m.y1, specF P m.ys, specF P m.g, specF P m.dl, specF P m.u, specF P m.rs, specF P m.eh, specF P m.w⟩
/-- largest absolute value of the first `n` entries -/
def sup (n : Nat) (a : Array Int) : Int := maxLt n (fun i => iabs (gi a i)) 0
def Str.sup (n : Nat) (s : Str) : Int := max (max (max (Pr.sup n s.m0) (Pr.sup n s.m1)) (max (Pr.sup n s.dl) (Pr.sup n s.st))) (max (max (Pr.sup n s.rs) (Pr.sup n s.up)) (Pr.sup n s.w))
def Mix.sup (n : Nat) (m : Mix) : Int := Pr.sup n m.y0 + Pr.sup n m.y1 + Pr.sup n m.ys + Pr.sup n m.g + Pr.sup n m.dl + Pr.sup n m.u + Pr.sup n m.rs + Pr.sup n m.eh + Pr.sup n m.w

/-- a cell of distances as first partner: transforms in the order of the jobs; largest entry -/
structure XCell where
  s : List XS
  b : Int
structure YCell where
  s : List YS
  b : Int
def nthS (S : Array Str) (i : Nat) : Str := S.getD i Str.zero
def xcell (P : Plan) (J : List Job) (S : Array Str) : XCell := ⟨J.map fun j => (nthS S j.x).xs P, J.foldl (fun m j => max m ((nthS S j.x).sup (2 ^ P.k))) 0⟩
def ycell (P : Plan) (J : List Job) (S : Array Str) : YCell :=
  let M := J.map fun j => mix (2 ^ P.k) j (nthS S j.y1) (nthS S j.y2)
  ⟨M.map (Mix.ys' P), M.foldl (fun m x => m + x.sup (2 ^ P.k)) 0⟩

/-! Sums over all jobs. The products of 64 bits are cut into halves of 32 bits; eight of them share two reductions. Pairs with an empty array (the transform of zero) are left out. -/
@[inline] def hi32 (x : UInt64) : UInt64 := x >>> 32
@[inline] def lo32 (x : UInt64) : UInt64 := x &&& 4294967295
/-- `2 ^ 32 h + l + t`, `R = 2 ^ 32` modulo the prime -/
@[inline] def redHL (red : UInt64 → UInt32) (R h l t : UInt64) : UInt32 := red ((red h).toUInt64 * R + (l + t))
@[inline] def rx (q : Array UInt32 × Array UInt32) (i : Nat) : UInt64 := at' q.1 i * at' q.2 i
@[specialize] def mb8 (red : UInt64 → UInt32) (R : UInt64) (n : Nat) (t : Array UInt32) (q0 q1 q2 q3 q4 q5 q6 q7 : Array UInt32 × Array UInt32) : Array UInt32 :=
  tab n fun i =>
    let a0 := rx q0 i; let a1 := rx q1 i; let a2 := rx q2 i; let a3 := rx q3 i; let a4 := rx q4 i; let a5 := rx q5 i; let a6 := rx q6 i; let a7 := rx q7 i
    redHL red R (hi32 a0 + hi32 a1 + hi32 a2 + hi32 a3 + hi32 a4 + hi32 a5 + hi32 a6 + hi32 a7) (lo32 a0 + lo32 a1 + lo32 a2 + lo32 a3 + lo32 a4 + lo32 a5 + lo32 a6 + lo32 a7) (at' t i)
@[specialize] def mb3 (red : UInt64 → UInt32) (R : UInt64) (n : Nat) (t : Array UInt32) (q0 q1 q2 : Array UInt32 × Array UInt32) : Array UInt32 :=
  tab n fun i =>
    let a0 := rx q0 i; let a1 := rx q1 i; let a2 := rx q2 i
    redHL red R (hi32 a0 + hi32 a1 + hi32 a2) (lo32 a0 + lo32 a1 + lo32 a2) (at' t i)
@[specialize] def psum (red : UInt64 → UInt32) (R : UInt64) (n : Nat) : List (Array UInt32 × Array UInt32) → Array UInt32 → Array UInt32
  | q0 :: q1 :: q2 :: q3 :: q4 :: q5 :: q6 :: q7 :: L, t => psum red R n L (mb8 red R n t q0 q1 q2 q3 q4 q5 q6 q7)
  | q0 :: q1 :: q2 :: L, t => psum red R n L (mb3 red R n t q0 q1 q2)
  | q :: L, t => psum red R n L (ma red n t q.1 q.2)
  | [], t => t
@[inline] def full (q : Array UInt32 × Array UInt32) : Bool := !(q.1.isEmpty || q.2.isEmpty)
def psA (n : Nat) (L : List (Array UInt32 × Array UInt32)) (t : Array UInt32) : Array UInt32 := psum redA 1073741823 n (L.filter full) t
def psB (n : Nat) (L : List (Array UInt32 × Array UInt32)) (t : Array UInt32) : Array UInt32 := psum redB 805306367 n (L.filter full) t
/-- `t` plus the sum of the products of all pairs -/
def Sp.sums (n : Nat) (t : Sp) (L : List (Sp × Sp)) : Sp := ⟨psA n (L.map fun p => (p.1.a, p.2.a)) t.a, psB n (L.map fun p => (p.1.b, p.2.b)) t.b⟩

/-- the sums of a pair: main part at the four corners, losses at the nodes; middle part at the two ends of the first distance, losses of the angle cell -/
structure Acc where
  p00 : Sp
  p01 : Sp
  p10 : Sp
  p11 : Sp
  l : Sp
  s0 : Sp
  s1 : Sp
  h : Sp
/-- the products of all jobs, added -/
def Acc.sum (n : Nat) (X : List XS) (Y : List YS) (t : Acc) : Acc :=
  let z := fun (f : XS → YS → Sp × Sp) => List.zipWith f X Y
  ⟨t.p00.sums n (z fun x y => (x.m0, y.y0)), t.p01.sums n (z fun x y => (x.m0, y.y1)), t.p10.sums n (z fun x y => (x.m1, y.y0)), t.p11.sums n (z fun x y => (x.m1, y.y1)),
    t.l.sums n ((z fun x y => (x.dl, y.g)) ++ (z fun x y => (x.st, y.dl)) ++ (z fun x y => (x.rs, y.u)) ++ z fun x y => (x.up, y.rs)),
    t.s0.sums n (z fun x y => (x.m0, y.ys)), t.s1.sums n (z fun x y => (x.m1, y.ys)), t.h.sums n ((z fun x y => (x.st, y.eh)) ++ z fun x y => (x.w, y.w))⟩
def Acc.zero (n : Nat) : Acc := let z := Sp.zero n; ⟨z, z, z, z, z, z, z, z⟩

/-- the table of one corner from the node sums `m` and the cell sums `s` -/
def table (n : Nat) (o : Int) (m s : Array Int) : Array Int :=
  let c := tab n fun k => gi s k + gi s (n - 1 - k)
  tab n fun k => gi m k + gi m ((n - k) % n) + max (gi c k) (gi c ((k + (n - 1)) % n)) + o
/-- tables of the pair term at the corners, unit `1 / (n U ^ 2)` times the unit of the coefficients; `o` is added -/
def pairT (P : Plan) (cv : UInt64) (o : Int) (X : XCell) (Y : YCell) : Array Int × Array Int × Array Int × Array Int :=
  let n := 2 ^ P.k; let t := Acc.sum n X.s Y.s (Acc.zero n)
  let s0 := (t.s0.add n t.h).back P cv; let s1 := (t.s1.add n t.h).back P cv
  let f := fun (p : Sp) (s : Array Int) => table n o ((p.add n t.l).back P cv) s
  (f t.p00 s0, f t.p01 s0, f t.p10 s1, f t.p11 s1)
/-- no sum leaves the range of the residues -/
def rangeOK (P : Plan) (X : XCell) (Y : YCell) : Bool := decide (2 * ((2 ^ P.k : Nat) * (X.b * Y.b)) < 11240984676627644417)

/-! ### Coefficients, areas -/
/-- what a string of a list is: bin; 0 for `D`, 1 for `N`, 2 for `D + tn / 1024 N` -/
structure PKey where
  i : Nat × Nat
  kind : Nat
  tn : Nat
deriving DecidableEq
def Bin.zero (i : Nat × Nat) : Bin := ⟨i, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def look (B : List Bin) (i : Nat × Nat) : Bin := (B.find? fun b => b.i == i).getD (Bin.zero i)
/-- largest value of `(c - k v)⁺` for `v0 ≤ v ku ≤ v1` -/
def rK (c k ku v0 v1 : Int) : Int := max 0 (max (c * ku - k * v0) (c * ku - k * v1))
/-- what the coefficients miss, all bins -/
def rest (n1 n2 ns ku : Nat) (V0 V1 : Nat × Nat → Nat) (Kn : Nat → Fin 2 → Fin 2 → Int) (B : List Bin) : Int :=
  sumLt n1 fun l => sumLt n2 fun j => let b := look B (l, j); let r := fun c k => rK c k ku (V0 (l, j)) (V1 (l, j))
    r b.cDD (Kn (l / ns) 0 0) + r b.cDN (Kn (l / ns) 0 1) + (r b.cND (Kn (l / ns) 1 0) + r b.cNN (Kn (l / ns) 1 1))
def Bin.vDD (b : Bin) : Int := covW b.cDD b.A 1 1
def Bin.vDN (b : Bin) : Int := covW b.cDN b.A b.tn 1024
def Bin.vND (b : Bin) : Int := covW b.cND b.A b.tn 1024
def Bin.vNN (b : Bin) : Int := covW b.cNN b.A (b.tn * b.tn) 1048576
/-- a bin inside the grid, with positive area, that points to the right strings -/
def Bin.ok (n1 n2 : Nat) (V0 : Nat × Nat → Nat) (kx ky : List PKey) (b : Bin) : Bool :=
  let z := fun (c v : Int) => c == 0 && v == 0
  let h := fun (K : List PKey) (s k t : Nat) => decide (K[s]? = some ⟨b.i, k, t⟩)
  decide (b.i.1 < n1) && decide (b.i.2 < n2) && decide (1 ≤ V0 b.i) &&
  (z b.cDD b.vDD || h kx b.sD 0 0 && h ky b.sD' 0 0) && (z b.cDN b.vDN || h kx b.sD 0 0 && h ky b.sN' 1 0) &&
  (z b.cND b.vND || h kx b.sN 1 0 && h ky b.sD' 0 0) && (z b.cNN b.vNN || h kx b.sN 1 0 && h ky b.sN' 1 0) &&
  (b.A == 0 || h kx b.sE 2 b.tn && h ky b.sE' 2 b.tn)
def nodupB : List (Nat × Nat) → Bool
  | [] => true
  | a :: L => !(L.contains a) && nodupB L
/-- the rounding `o'` pays for the coefficients -/
def binsOK (n1 n2 ns ku n U : Nat) (V0 V1 : Nat × Nat → Nat) (Kn : Nat → Fin 2 → Fin 2 → Int) (kx ky : List PKey) (B : List Bin) (o' : Int) : Bool :=
  decide (0 < ku) && nodupB (B.map Bin.i) && B.all (Bin.ok n1 n2 V0 kx ky) && decide (2 * rest n1 n2 ns ku V0 V1 Kn B * (n * (U * U)) ≤ ku * o')

end SigmaFifteen.Pr
