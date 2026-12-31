import Solutions.Sigma15.Num
/-!
# The integer checker: strings of one region on one cell of distances (`CHECKER.md`)

Positions are natural numbers, unit `2 π / TU`; a tile has `T = TU / n` units. Strings are natural numbers modulo `B ^ n - 1`, `B = 2 ^ w`.
-/
set_option autoImplicit false
namespace SigmaFifteen.Num

/-! ### Formats and deposits -/
/-- `n` tiles, lanes of `w` bits, the tile `T`, `BN = B ^ n - 1`, `J` all ones -/
structure Fmt where
  (n w T BN J : ℕ)
def mkFmt (n w : ℕ) : Fmt := ⟨n, w, TU /' n, 1 <<' (w *' n) -' 1, (1 <<' (w *' n) -' 1) /' (1 <<' w -' 1)⟩
/-- `c` at the position `p` -/
def put (F : Fmt) (c p : ℕ) : ℕ := c <<' (F.w *' (p %' F.n))
/-- `x - y` or `y - x` at the position `p`, as a residue -/
def sput (F : Fmt) (sg : Bool) (x y p : ℕ) : ℕ := cond sg (put F x p +' (F.BN -' put F y p)) (put F y p +' (F.BN -' put F x p))

/-- Accumulators: first values of the tails at the two distances, tails at the grid angles inside (one position lower), `dl`, `rs`, runs of full tiles before
an end (`+`, `-`), and whole turns (`+`, `-`). -/
structure Acc where
  (U0 U1 V0 V1 DL RS Rp Rm Cp Cm : ℕ)
def Acc.zero : Acc := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- the first value: at the tile `i` -/
def Acc.first (F : Fmt) (sg : Bool) (i t0 t1 k : ℕ) (A : Acc) : Acc :=
  ⟨A.U0 +' sput F sg t0 0 i, A.U1 +' sput F sg t1 0 i, A.V0, A.V1, A.DL, A.RS +' put F k i, A.Rp, A.Rm, A.Cp, A.Cm⟩
/-- a run of full tiles before the tile `i` -/
def Acc.run (F : Fmt) (sg : Bool) (i : ℕ) (A : Acc) : Acc :=
  ⟨A.U0, A.U1, A.V0, A.V1, A.DL, A.RS, cond sg (A.Rp +' 1 <<' (F.w *' i)) A.Rp, cond sg A.Rm (A.Rm +' 1 <<' (F.w *' i)), A.Cp, A.Cm⟩
/-- the tails `t0 - h`, `t1 - h` at the grid angle `i + 1`, with the error `k` -/
def Acc.inner (F : Fmt) (sg : Bool) (i t0 t1 h k : ℕ) (A : Acc) : Acc :=
  ⟨A.U0, A.U1, A.V0 +' sput F sg t0 h i, A.V1 +' sput F sg t1 h i, A.DL +' put F k i, A.RS, A.Rp, A.Rm, A.Cp, A.Cm⟩
def Acc.turn (sg : Bool) (A : Acc) : Acc :=
  ⟨A.U0, A.U1, A.V0, A.V1, A.DL, A.RS, A.Rp, A.Rm, cond sg (A.Cp +' 1) A.Cp, cond sg A.Cm (A.Cm +' 1)⟩

/-! ### Units -/
/-- mean of `(x - g + P u)₊`, `u` uniform in `[-1, 1]`, rounded down -/
def law (x g P : ℕ) : ℕ := cond (Nat.ble (g +' P) x) (x -' g) (cond (Nat.ble (x +' P) g) 0 ((fun v => v *' v /' (4 *' P)) (x +' P -' g)))
/-- the grid angles `i + 1, …, i + fuel` inside an end; `x0`, `x1`: its mean positions at the two distances -/
def endIn (F : Fmt) (sg : Bool) (x0 x1 P c h k : ℕ) : ℕ → ℕ → Acc → Acc
  | 0, _, A => A
  | fuel + 1, i, A => endIn F sg x0 x1 P c h k fuel (i +' 1) (A.inner F sg i (law x0 (F.T *' (i +' 1)) P +' c) (law x1 (F.T *' (i +' 1)) P +' c) h k)

/-- An end. The tail at a grid angle exceeds the interpolated `law` by at most the part `c` of the smaller slope and falls short of it by at most the
chord error in the distance; `χ` is the sum of both, and `law + c - χ / 2` is in the middle.
Mean positions `x0`, `x1` at the two distances, slopes `p`, `q` (absolute values) in the box, half travel `v`, deviation `k`; its positions lie in `[lo, hi]`. -/
def uendAux (F : Fmt) (sg : Bool) (x0 x1 v P m k lo hi : ℕ) (A : Acc) : Acc :=
  (fun c χ => (fun i0 => endIn F sg x0 x1 P c (χ /' 2) (k +' χ -' χ /' 2 +' 2) (hi /' F.T -' i0) i0
    ((A.first F sg i0 (x0 -' i0 *' F.T) (x1 -' i0 *' F.T) k).run F sg i0)) (lo /' F.T))
  (nmin (cdiv m 2) (cdiv (m *' m) (12 *' P))) (nmin (cdiv v 2) (cdiv (v *' v) (4 *' P)) +' nmin (cdiv m 2) (cdiv (m *' m) (12 *' P)))

/-- The numbers of an end from its hint: `a` (13 bits) table angle, coefficients of `θ`. -/
structure EndP where
  (x0 x1 v P m lo hi : ℕ)
def H0 : ℕ := 549755813888
def endP (h k : ℕ) : EndP :=
  (fun a c p q v => (fun r => ⟨a +' c -' 4096 *' fld h 97, a +' c +' 4096 *' fld h 97 -' 2 *' H0, v, nmax (nmax p q) 1, nmin p q, a +' c -' H0 -' r, a +' c -' H0 +' r⟩) (p +' q +' v +' k))
    ((h %' 8192) *' STEP) (4096 *' fld h 13) (4096 *' adist (fld h 41) h0) (4096 *' adist (fld h 69) h0) (4096 *' adist (fld h 97) h0)
/-- nothing was cut at `0` -/
def endOK (h k : ℕ) : Bool := Nat.ble (H0 +' 4096 *' (adist (fld h 41) h0 +' adist (fld h 69) h0 +' adist (fld h 97) h0) +' k) ((h %' 8192) *' STEP +' 4096 *' fld h 13) && Nat.ble 1 k
def uend (F : Fmt) (sg : Bool) (h k : ℕ) (A : Acc) : Acc := (fun e => uendAux F sg e.x0 e.x1 e.v e.P e.m k e.lo e.hi A) (endP h k)

/-- `(b - g)₊ - (a - g)₊` cut at `0` -/
def seg (a b g : ℕ) : ℕ := (b -' g) -' (a -' g)
/-- the part before `g` -/
def segB (a b g : ℕ) : ℕ := (g -' a) -' (g -' b)
def crudeIn (F : Fmt) (sg : Bool) (sl sh el eh t : ℕ) : ℕ → ℕ → Acc → Acc
  | 0, _, A => A
  | fuel + 1, i, A => crudeIn F sg sl sh el eh t fuel (i +' 1)
      ((fun g => (fun U L => (fun s => A.inner F sg i s s 0 (nmax (U -' s) (nmax (segB sl eh g -' (t -' s)) ((t -' s) -' segB sh el g)))) ((U +' L) /' 2)) (seg sl eh g) (seg sh el g))
        (F.T *' (i +' 1)))
/-- An interval with start in `[sl, sh]` and end in `[el, eh]`. -/
def ucrude (F : Fmt) (sg : Bool) (sl sh el eh : ℕ) (A : Acc) : Acc :=
  (fun U L => (fun t => (fun i0 => crudeIn F sg sl sh el eh t (eh /' F.T -' i0) i0 (A.first F sg i0 t t (U -' t))) (sl /' F.T)) ((U +' L) /' 2)) (eh -' sl) (el -' sh)

/-! ### Lattice points
`idx = 128 (j + 64) + (i + 64)` for the point `(2 i + j, √3 j)`. -/
def S3 : ℕ := 464943848
def ptX (idx : ℕ) : ℕ := ((2 *' (idx %' 128) +' idx /' 128) <<' 28 +' neg (192 <<' 28)) %' PM
def ptJ (idx : ℕ) : ℕ := ((idx /' 128) *' S3 +' neg (64 *' S3)) %' PM
def ptN (idx : ℕ) : ℕ := (fun x y => x *' x +' 3 *' (y *' y)) (adist (2 *' (idx %' 128) +' idx /' 128) 192) (adist (idx /' 128) 64)

/-! ### Tests at a table angle -/
/-- bounds of `G`: `2 ^ 113` times the lower bound plus `5 c0`, … -/
def gA (tab : ℕ) (b : Box) (C : Cell) (idx a : ℕ) : ℕ := (fun e => bias (gP0 b C (ptX idx) (ptJ idx) (ptN idx) (cosR e) (sinR e))) (entry tab a)
/-- `r + 2 e(a)·(l - y) > 0` on the box; then `G > 0`, as `|l|² ≥ 2 l·y` in the hexagon -/
def outhex (tab : ℕ) (b : Box) (C : Cell) (idx a : ℕ) : Bool :=
  (fun e => (fun z => Nat.blt (5 *' c0 +' rngR z +' (b.eY +' C.k0 +' 4) <<' 29) (rngC z +' C.rl <<' 28)) (bias (gU b (ptX idx) (ptJ idx) (cosR e) (sinR e)))) (entry tab a)
/-- `G > 0` on the box: `lo - err(lo) > 0`, or by `outhex` -/
def outside (tab : ℕ) (b : Box) (C : Cell) (idx a : ℕ) : Bool :=
  (fun z => (fun l => Nat.blt (errN b C (ptN idx) 0 l) l) ((rngC z -' rngR z -' 5 *' c0) >>' 113)) (gA tab b C idx a) || outhex tab b C idx a
/-- `G ≤ 0` on the box -/
def inside (tab : ℕ) (b : Box) (C : Cell) (idx a : ℕ) : Bool :=
  (fun z => Nat.blt (errN b C (ptN idx) 0 0) ((5 *' c0 -' (rngC z +' rngR z)) >>' 113)) (gA tab b C idx a)
/-- sign of `V` on the box: `sg = 1` positive -/
def sideOK (tab : ℕ) (b : Box) (C : Cell) (idx sg a : ℕ) : Bool :=
  (fun e => Nat.ble 1 (slope b C sg 0 (bias (gV b (ptX idx) (ptJ idx) (cosR e) (sinR e))))) (entry tab a)
/-- the circle misses the closed disk -/
def noarc (b : Box) (C : Cell) (idx : ℕ) : Bool :=
  (fun T Q e => (fun z1 z2 => Nat.blt (absSum z1 -' adist (lane z1 0) c0 +' e) (lane z1 0 -' c0) || Nat.blt (absSum z2 -' adist (lane z2 0) c0 +' e) (c0 -' lane z2 0))
      (bias (T +' neg Q)) (bias (T +' Q)))
    (((ptN idx) <<' 56 +' neg ((C.R *' C.R +' (ptX idx *' b.Yx +' ptJ idx *' b.Yy) <<' 1) %' PM)) %' PM)
    ((2 *' (C.R *' b.Q)) %' PM)
    ((2 *' C.Rp *' (b.eY +' 4)) +' 2 *' (C.rp *' (b.eq +' 1)) +' 2 *' C.rho *' b.q2 +' 1)

/-! ### Records
Disk record, 320 bits: idx 14, kind 2, flag of the end 3, flag of the start 3, three pointers 9 each, then two hints of 125 bits, or four table angles of 13 bits. -/
def rf (h k w : ℕ) : ℕ := (h >>' k) %' (1 <<' w)
/-- range record: start in `[sl, sh]`, end in `[el, eh]`, 44 bits each, idx 14, flags 3 and 3, pointers 27 -/
def rgp (sl sh el eh tag : ℕ) : ℕ := sl +' sh <<' 44 +' el <<' 88 +' eh <<' 132 +' tag <<' 176
/-- State of the first pass: fine so far, last index, set of disks, ranges, accumulators, numbers of flags at ends and at starts. -/
structure DS where
  ok : Bool
  (prev X RG : ℕ)
  A : Acc
  (nE nS : ℕ)
/-- kind 1: two regular ends -/
def dreg (tab : ℕ) (b : Box) (C : Cell) (F : Fmt) (k h : ℕ) (s : DS) : DS :=
  (fun idx fE fS hs he => (fun ks ke => (fun ps pe =>
    ⟨s.ok && Nat.blt s.prev idx && endOK hs ks && endOK he ke && Nat.ble ps.hi pe.lo && Nat.blt pe.hi (ps.lo +' TU) && Nat.blt pe.hi 17592186044416,
      idx, s.X +' 1 <<' idx, s.RG +' rgp ps.lo ps.hi pe.lo pe.hi (idx +' (fE +' fS <<' 3) <<' 14 +' rf h 22 27 <<' 20) <<' (224 *' k),
      cond (Nat.beq fE 0) (uend F false he ke (cond (Nat.beq fS 0) (uend F true hs ks s.A) s.A)) (cond (Nat.beq fS 0) (uend F true hs ks s.A) s.A),
      s.nE +' cond (Nat.beq fE 0) 0 1, s.nS +' cond (Nat.beq fS 0) 0 1⟩) (endP hs ks) (endP he ke))
      (endK tab b C (ptX idx) (ptJ idx) (ptN idx) 0 hs) (endK tab b C (ptX idx) (ptJ idx) (ptN idx) 1 he))
    (rf h 0 14) (rf h 16 3) (rf h 19 3) (rf h 49 125) (rf h 174 125)
/-- kinds 2 and 3: ranges from tests at table angles; kind 3: no angle inside is known -/
def dcru (tab : ℕ) (b : Box) (C : Cell) (F : Fmt) (k h : ℕ) (inn : Bool) (s : DS) : DS :=
  (fun idx ol il ir or => (fun sl eh => (fun sh el =>
    ⟨s.ok && Nat.blt s.prev idx && Nat.beq (rf h 16 6) 0 && Nat.blt ol or && Nat.blt or (ol +' NA) && Nat.blt eh 17592186044416 && outside tab b C idx ol && sideOK tab b C idx 0 ol &&
        outside tab b C idx or && sideOK tab b C idx 1 or &&
        cond inn (Nat.ble ol il && Nat.ble il ir && Nat.ble ir or && inside tab b C idx il && inside tab b C idx ir) true,
      idx, s.X +' 1 <<' idx, s.RG +' rgp sl sh el eh (idx +' rf h 22 27 <<' 20) <<' (224 *' k), ucrude F false sl sh el eh s.A, s.nE, s.nS⟩)
      (cond inn (il *' STEP) eh) (cond inn (ir *' STEP) sl)) (ol *' STEP) (or *' STEP))
    (rf h 0 14) (rf h 49 13) (rf h 62 13) (rf h 75 13) (rf h 88 13)
def dstep (tab : ℕ) (b : Box) (C : Cell) (F : Fmt) (k h : ℕ) (s : DS) : DS :=
  (fun kd => cond (Nat.beq kd 1) (dreg tab b C F k h s) (dcru tab b C F k h (Nat.beq kd 2) s)) (rf h 14 2)
/-- first pass: `H` holds the records `k, k + 1, …` -/
def disks (tab : ℕ) (b : Box) (C : Cell) (F : Fmt) (H : ℕ) : ℕ → ℕ → DS → DS
  | 0, _, s => s
  | fuel + 1, k, s => disks tab b C F H fuel (k +' 1) (dstep tab b C F k (rf H (320 *' k) 320) s)

/-- State of the second pass -/
structure PS where
  ok : Bool
  A : Acc
  (nc : ℕ)
/-- a pair that cancels: end of the first, start of the second drop out; the four numbers of `a` come first in angle -/
def pcan (as ae el bs bs' be : ℕ) : Bool := Nat.ble as bs && Nat.ble bs' ae && Nat.ble el be
/-- One pair; `ea`, `eb` range records of `a` and `b`, `d` its direction, `ua`, `ub` whole turns (in positions) added to `a`, `b`. -/
def pair (F : Fmt) (d ea eb ua ub : ℕ) (s : PS) : PS :=
  (fun sla sha ela eha slb shb elb ehb c1 c1' c2 c2' =>
    (fun ok => cond (c1 || c1' || c2 || c2')
      (cond (c1 && c1' && !c2 && !c2')
        ⟨ok && Nat.ble sha slb && Nat.ble shb ela && Nat.ble eha elb, cond (Nat.beq ub 0) (cond (Nat.beq ua 0) s.A (s.A.turn true)) (s.A.turn false), s.nc +' 1⟩
        ⟨ok && (c2 && c2' && !c1 && !c1') && Nat.ble shb sla && Nat.ble sha elb && Nat.ble ehb ela, cond (Nat.beq ua 0) (cond (Nat.beq ub 0) s.A (s.A.turn true)) (s.A.turn false), s.nc +' 1⟩)
      (cond (Nat.ble eha slb || Nat.ble ehb sla) ⟨ok, s.A, s.nc⟩
        ⟨ok, ucrude F true (nmax sla slb) (nmax sha shb) (nmin ela elb) (nmin eha ehb) s.A, s.nc⟩))
    (s.ok && Nat.ble (2 *' ehb) (2 *' sla +' TU) && Nat.ble (2 *' eha) (2 *' slb +' TU)))
  (rf ea 0 44 +' ua) (rf ea 44 44 +' ua) (rf ea 88 44 +' ua) (rf ea 132 44 +' ua) (rf eb 0 44 +' ub) (rf eb 44 44 +' ub) (rf eb 88 44 +' ub) (rf eb 132 44 +' ub)
  (Nat.beq (rf ea 190 3) (d +' 1)) (Nat.beq (rf eb 193 3) (d +' 4)) (Nat.beq (rf eb 190 3) (d +' 4)) (Nat.beq (rf ea 193 3) (d +' 1))
/-- choice of the turn -/
def pairT (F : Fmt) (d ea eb : ℕ) (s : PS) : PS :=
  (fun ca cb => cond (Nat.blt (cb +' TU) ca) (pair F d ea eb 0 TU s) (cond (Nat.blt (ca +' TU) cb) (pair F d ea eb TU 0 s) (pair F d ea eb 0 0 s)))
    (rf ea 0 44 +' rf ea 132 44) (rf eb 0 44 +' rf eb 132 44)
/-- the pair in the direction `d` whose second index is `idxb`, if that disk has arcs -/
def pstep (F : Fmt) (X RG d idxb kb ea : ℕ) (s : PS) : PS :=
  cond (Nat.beq (rf X idxb 1) 0) s
    ((fun eb => (fun s' => ⟨s'.ok && Nat.beq (rf eb 176 14) idxb, s'.A, s'.nc⟩) (pairT F d ea eb s)) (rf RG (224 *' kb) 224))
def pairs (F : Fmt) (X RG : ℕ) : ℕ → ℕ → PS → PS
  | 0, _, s => s
  | fuel + 1, k, s => pairs F X RG fuel (k +' 1)
      ((fun ea => (fun idx => pstep F X RG 2 (idx -' 127) (rf ea 214 9) ea (pstep F X RG 1 (idx +' 128) (rf ea 205 9) ea (pstep F X RG 0 (idx +' 1) (rf ea 196 9) ea s)))
        (rf ea 176 14)) (rf RG (224 *' k) 224))

/-- the disks without arcs: indices of 14 bits; returns their set -/
def noarcs (b : Box) (C : Cell) (H : ℕ) : ℕ → ℕ → ℕ → Bool × ℕ
  | 0, _, Y => (true, Y)
  | fuel + 1, k, Y => (fun idx => (fun p => (noarc b C idx && p.1, p.2)) (noarcs b C H fuel (k +' 1) (Nat.lor Y (1 <<' idx)))) (rf H (14 *' k) 14)

/-! ### The four strings -/
structure S4 where
  (m0 m1 dl rs : ℕ)
/-- residue of a digit string plus `2 ^ 80` in every lane: `1 +` whole turns `-` runs `+` first values `+` differences of the tails inside -/
def digits (F : Fmt) (D Cp Cm U V : ℕ) : ℕ :=
  ((F.T *' (1 +' Cp) +' 1 <<' 80 -' F.T *' Cm) *' F.J +' F.BN <<' 64 -' F.T *' D +' U %' F.BN +' (V %' F.BN) <<' F.w -' V %' F.BN) %' F.BN
/-- lanes in `[0, T]`: the cut lanes, and what was cut off -/
def clampLo (F : Fmt) (x : ℕ) : ℕ := monus (F.w -' 1) (F.J <<' (F.w -' 1)) x (F.J <<' 80)
def cutLo (F : Fmt) (x : ℕ) : ℕ := monus (F.w -' 1) (F.J <<' (F.w -' 1)) (F.J <<' 80) x
def cutHi (F : Fmt) (y : ℕ) : ℕ := monus (F.w -' 1) (F.J <<' (F.w -' 1)) y (F.T *' F.J)
def finish (F : Fmt) (A : Acc) : S4 :=
  (fun D => (fun x0 x1 => (fun y0 y1 => (fun c0 c1 => ⟨y0 -' c0, y1 -' c1, A.DL %' F.BN, A.RS %' F.BN +' cutLo F x0 +' cutLo F x1 +' c0 +' c1⟩) (cutHi F y0) (cutHi F y1))
      (clampLo F x0) (clampLo F x1)) (digits F D A.Cp A.Cm A.U0 A.V0) (digits F D A.Cp A.Cm A.U1 A.V1))
    (((A.Rm -' A.Rp) /' (1 <<' F.w -' 1)) %' F.BN)

/-- `dl` and `rs` are at most `2 ^ 48` in every lane -/
def s4OK (F : Fmt) (s : S4) : Bool :=
  Nat.beq (monus (F.w -' 1) (F.J <<' (F.w -' 1)) s.dl (F.J <<' 48)) 0 && Nat.beq (monus (F.w -' 1) (F.J <<' (F.w -' 1)) s.rs (F.J <<' 48)) 0

/-! ### The disks that matter for a cell: `| |l| - r | ≤ 2 q`, `2 q < 2.3095` -/
/-- `4619 / 2000` at scale `2 ^ 28` -/
def Q2 : ℕ := 619951129
/-- `|l| ≤ r + 2.3095` -/
def annIn (C : Cell) (idx : ℕ) : Bool := Nat.ble ((ptN idx) <<' 56) ((C.rp +' Q2) *' (C.rp +' Q2))
/-- `|l| < r - 2.3095` for the smallest `r` -/
def annLo (C : Cell) (idx : ℕ) : Bool := Nat.blt Q2 C.rl && Nat.blt ((ptN idx) <<' 56) ((C.rl -' Q2) *' (C.rl -' Q2))
/-- Members of `AN` are not too far, and all others are too far or too near. -/
def annOK (C : Cell) (AN : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, idx => cond (Nat.beq (rf AN idx 1) 0) (annLo C idx || !annIn C idx) (annIn C idx) && annOK C AN fuel (idx +' 1)

/-- Hints of a region: number of disks with arcs and their records, number of disks without arcs and their indices. -/
structure RegH where
  (cnt recs cnt' recs' : ℕ)
def pass1 (tab : ℕ) (b : Box) (C : Cell) (F : Fmt) (H : RegH) : DS := disks tab b C F H.recs H.cnt 0 ⟨true, 0, 0, 0, Acc.zero, 0, 0⟩
def pass2 (F : Fmt) (H : RegH) (s : DS) : PS := pairs F s.X s.RG H.cnt 0 ⟨true, s.A, 0⟩
/-- `AN`: the set of disks that may matter for the cell -/
def regionOK (tab : ℕ) (b : Box) (C : Cell) (F : Fmt) (AN : ℕ) (H : RegH) : Bool :=
  (fun s => (fun t => (fun q => s.ok && t.ok && q.1 && Nat.beq (Nat.lor s.X q.2) AN && Nat.beq s.nE t.nc && Nat.beq s.nS t.nc &&
      Nat.beq (t.A.Rp +' (t.A.Rm -' t.A.Rp) /' (1 <<' F.w -' 1) *' (1 <<' F.w -' 1)) t.A.Rm)
    (noarcs b C H.recs' H.cnt' 0 0)) (pass2 F H s)) (pass1 tab b C F H)
def region (tab : ℕ) (b : Box) (C : Cell) (F : Fmt) (H : RegH) : S4 := finish F (pass2 F H (pass1 tab b C F H)).A

/-- nothing is known: all digits lie in `[0, 1]` -/
def S4.triv (F : Fmt) : S4 := ⟨F.T /' 2 *' F.J, F.T /' 2 *' F.J, 0, (F.T /' 2 +' 1) *' F.J⟩
end SigmaFifteen.Num
