import Solutions.Sigma15.NumS
/-!
# The integer checker: better units (`CHECKER.md`, 3)

* a **tangent arc**: the half width is `√t`, `t` linear in the coordinates of the box up to an error, the center known up to an error; means in closed form;
* a **gap** or a small **lens** between two linear ends;
* an arc **swallowed** by another one.
-/
set_option autoImplicit false
namespace SigmaFifteen.Num

/-! ### Square roots -/
def sqN (x : ℕ) : ℕ → ℕ → ℕ
  | 0, r => r
  | fuel + 1, r => sqN x fuel ((r +' x /' r) /' 2)
/-- Newton's method; `sqOK` checks the result -/
def sq (x : ℕ) : ℕ := cond (Nat.beq x 0) 0 ((fun r => (fun q => cond (Nat.blt q r) q r) (x /' r)) (sqN x 6 (1 <<' ((Nat.log2 x) /' 2 +' 1))))
def sqOK (x r : ℕ) : Bool := Nat.ble (r *' r) x && Nat.blt x ((r +' 1) *' (r +' 1))

/-! ### A tangent arc -/
/-- Center `fc ± df` (positions), half width `√t`, `|t - (m - o + P u + (m1 - m0) / 2 z)| ≤ e` (positions squared), `m = (m0 + m1) / 2`, `u` uniform;
`m0`, `m1` at the two distances; `v = |m1 - m0| / 2`. -/
structure Tan where
  ok : Bool
  (fc df m0 m1 o P v e : ℕ)
/-- `lc` with `|1 / (r R) - lc| ≤ dl` (scale `2 ^ 40`), `R = |y - l|` in `[Rlo, Rhi]`, `|G| ≤ gm`, `w ≥ |V| / R`, `z` the biased polynomial `G` -/
def tanT (z eg gm lc dl w : ℕ) (fc df : ℕ) (ok : Bool) : Tan :=
  (fun x y vz s6 cm W2 => (fun P0 v C2 => (fun P => (fun m => ⟨ok && Nat.ble cm (1 <<' 37), fc, df, cond (Nat.blt (lane z 10) c0) m (m +' 2 *' v), cond (Nat.blt (lane z 10) c0) (m +' 2 *' v) m,
          (13 *' c0 *' lc) /' (6 <<' 100) +' v, P, v,
          (((absSum z -' adist (lane z 0) c0 -' nmax x y -' vz) *' lc) >>' 100) +' (eg *' (lc +' dl)) <<' 12 +' (gm *' dl) <<' 12 +' W2 +' C2 +' (P -' P0) +' cm <<' 9 +' 8⟩)
        ((s6 *' lc) /' (6 <<' 100) +' W2 +' C2)) (nmax P0 (nmax (v /' 2) (1 <<' 44))))
      (((nmax x y) *' lc) >>' 100) ((vz *' lc) >>' 100) ((cm *' cm) /' 22 +' 1))
    (adist (lane z 7) c0) (adist (lane z 8) c0) (adist (lane z 10) c0) (26 *' c0 -' (6 *' lane z 0 +' 2 *' lane z 14 +' 2 *' lane z 16 +' 3 *' lane z 20))
    ((gm *' (lc +' dl)) >>' 28 +' (w *' w) >>' 39 +' 2) ((w *' w *' 65) >>' 7 +' 1)
/-- twice the center and twice the radius of the range of a polynomial of scale `2 ^ 56`, now at scale `2 ^ 28` -/
def tanA (b : Box) (C : Cell) (a z zU zV : ℕ) : Tan :=
  (fun ek => (fun uc ur vc vr => (fun Rlo Rh eg => (fun w gm => (fun Rhi => (fun l1 l0 => (fun dl =>
        tanT z eg gm (l0 +' dl) dl w (cond (Nat.blt (rngC zV) (5 *' c0)) (a *' STEP +' (vc <<' 40) /' Rlo) (a *' STEP -' (vc <<' 40) /' Rlo))
          ((vr <<' 40) /' Rlo +' (vc <<' 40) /' Rlo -' (vc <<' 40) /' Rhi +' (w *' w *' w) /' (5 <<' 80) +' 80)
          (Nat.blt (rngC zU +' 2 *' ur <<' 28) (5 *' c0) && Nat.blt (1 <<' 27) Rlo && Nat.ble w (1 <<' 37) && Nat.ble gm (1 <<' 28) && Nat.ble ((vc <<' 40) /' Rlo) (a *' STEP)))
        ((l1 -' l0) /' 2 +' 1)) ((1 <<' 96) /' (C.rl *' Rlo) +' 1) ((1 <<' 96) /' (C.rp *' Rhi)))
      (Rh +' ((Rh *' w) >>' 40 *' w) >>' 40 +' 2)) (((vc +' vr) <<' 40) /' Rlo +' 1) (absG z +' eg))
    (uc -' ur) (uc +' ur) (errG b C 0 (absG z))) ((adist (rngC zU) (5 *' c0)) >>' 29 +' 1) (rngR zU >>' 29 +' ek) ((adist (rngC zV) (5 *' c0)) >>' 29) (rngR zV >>' 29 +' ek))
  (b.eY +' C.k0 +' 4)
/-- the model of the arc of the disk `idx` near the table angle `a` -/
def tan (tab : ℕ) (b : Box) (C : Cell) (idx a : ℕ) : Tan :=
  (fun e => (fun X J c s => tanA b C a (bias (gP0 b C X J (ptN idx) c s)) (bias (gU b X J c s)) (bias (gV b X J c s))) (ptX idx) (ptJ idx) (cosR e) (sinR e)) (entry tab a)

/-- `(T - d)₊² (2 T + d)` -/
def fd (T d : ℕ) : ℕ := (T -' d) *' (T -' d) *' (2 *' T +' d) *' (Nat.ble d T).toNat
/-- The roots: `m0 ± P`, `m1 ± P`, the largest and the least value of `t` -/
structure Rts where
  (a0 b0 a1 b1 hm hl : ℕ)
def rts (t : Tan) : Rts := ⟨sq (t.m0 +' t.P -' t.o), sq (t.m0 -' t.P -' t.o), sq (t.m1 +' t.P -' t.o), sq (t.m1 -' t.P -' t.o),
  sq (nmax t.m0 t.m1 +' t.P +' t.e -' t.o), sq (nmin t.m0 t.m1 -' t.P -' t.e -' t.o)⟩
def rtsOK (t : Tan) (r : Rts) : Bool :=
  sqOK (t.m0 +' t.P -' t.o) r.a0 && sqOK (t.m0 -' t.P -' t.o) r.b0 && sqOK (t.m1 +' t.P -' t.o) r.a1 && sqOK (t.m1 -' t.P -' t.o) r.b1 &&
    sqOK (nmax t.m0 t.m1 +' t.P +' t.e -' t.o) r.hm && sqOK (nmin t.m0 t.m1 -' t.P -' t.e -' t.o) r.hl
/-- mean of `(√t - d)₊` at the two distances -/
def tw0 (P : ℕ) (r : Rts) (d : ℕ) : ℕ := (fd r.a0 d -' fd r.b0 d) /' (6 *' P)
def tw1 (P : ℕ) (r : Rts) (d : ℕ) : ℕ := (fd r.a1 d -' fd r.b1 d) /' (6 *' P)
/-- its error: chord in the distance, error of `t`, rounding -/
def tch (P v e : ℕ) (r : Rts) (d : ℕ) : ℕ :=
  cdiv (v *' (nmax (nmax r.a0 r.a1 +' 1 -' d -' (nmin r.a0 r.a1 -' d)) (nmax r.b0 r.b1 +' 1 -' d -' (nmin r.b0 r.b1 -' d)))) (4 *' P) +'
    cdiv (e *' (r.hm +' 1 -' d -' (r.hl -' d))) (2 *' P) +' cdiv (2 *' (r.hm +' 1) *' (r.hm +' 1 -' d)) P +' 4
/-- tails at the grid angles; `L0`, `L1` mean lengths, `kk` their error plus that of the center (needed only before the center) -/
def tanIn (F : Fmt) (sg : Bool) (t : Tan) (r : Rts) (L0 L1 kk : ℕ) : ℕ → ℕ → Acc → Acc
  | 0, _, A => A
  | fuel + 1, i, A => tanIn F sg t r L0 L1 kk fuel (i +' 1)
      ((fun g => (fun d => (fun x0 x1 c => cond (Nat.ble t.fc g) (A.inner F sg i x0 x1 0 (t.df +' c)) (A.inner F sg i (L0 -' x0) (L1 -' x1) 0 (kk +' c)))
          (tw0 t.P r d) (tw1 t.P r d) (tch t.P t.v t.e r d)) (adist g t.fc)) (F.T *' (i +' 1)))
/-- the closed form needs a wide range of `t` (always true for a record made by `tanT`); otherwise only the ranges of the ends are used -/
def utan (F : Fmt) (sg : Bool) (t : Tan) (r : Rts) (A : Acc) : Acc :=
  cond (Nat.ble (1 <<' 44) t.P && Nat.ble t.v (4 *' t.P) && Nat.ble t.e (16 *' t.P))
    ((fun L0 L1 c => (fun i0 => tanIn F sg t r L0 L1 (t.df +' c) ((t.fc +' t.df +' r.hm +' 1) /' F.T -' i0) i0 (A.first F sg i0 L0 L1 c)) ((t.fc -' t.df -' r.hm -' 1) /' F.T))
      (2 *' tw0 t.P r 0) (2 *' tw1 t.P r 0) (2 *' tch t.P t.v t.e r 0))
    (ucrude F sg (t.fc -' t.df -' r.hm -' 1) (t.fc +' t.df) (t.fc -' t.df) (t.fc +' t.df +' r.hm +' 1) A)

/-! ### A gap or a small lens -/
def gapIn (F : Fmt) (sg : Bool) (s0 s1 k : ℕ) : ℕ → ℕ → Acc → Acc
  | 0, _, A => A
  | fuel + 1, i, A => gapIn F sg s0 s1 k fuel (i +' 1) (A.inner F sg i s0 s1 0 k)
/-- the interval `[a, max a b]` between two linear ends with the hints `ha`, `hb`, ranges `[al, ah]`, `[bl, bh]`, whole turns `ta`, `tb` (in positions) included in the ranges;
a mean length cut at `0` leaves the middle of its range, which costs what was cut off -/
def ugap (F : Fmt) (sg : Bool) (ha hb al ah bl bh ta tb : ℕ) (A : Acc) : Acc :=
  cond (Nat.ble bh al) A
    ((fun p q v ka kb => (fun P m => (fun c => (fun χ => (fun l0 l1 => (fun t0 t1 k => (fun i0 => gapIn F sg (t0 /' 2) (t1 /' 2) (nmax t0 t1 /' 2 +' k +' 1) ((nmax ah bh) /' F.T -' i0) i0
            (A.first F sg i0 t0 t1 k)) (al /' F.T))
          (l0 -' χ /' 2) (l1 -' χ /' 2) (ka +' kb +' χ -' χ /' 2 +' (χ /' 2 -' nmin l0 l1) +' 2))
          (law ((endP hb 0).x0 +' tb) ((endP ha 0).x0 +' ta) P +' c) (law ((endP hb 0).x1 +' tb) ((endP ha 0).x1 +' ta) P +' c))
        (nmin (cdiv v 2) (cdiv (v *' v) (4 *' P)) +' c)) (nmin (cdiv m 2) (cdiv (m *' m) (12 *' P)))) (nmax (nmax p q) 1) (nmin p q))
      (4096 *' adist (fld hb 41) (fld ha 41)) (4096 *' adist (fld hb 69) (fld ha 69)) (4096 *' adist (fld hb 97) (fld ha 97))
      ((ah -' al) /' 2 -' ((endP ha 0).hi -' (endP ha 0).lo) /' 2) ((bh -' bl) /' 2 -' ((endP hb 0).hi -' (endP hb 0).lo) /' 2))

/-! ### Records
As before; new: kind 0 (a tangent arc, table angle at bit 49), arcs of any kind with both flags set are swallowed, the bit 223 of a range record marks two regular ends. -/
/-- an arc with ranges only, of which `dep` is the deposit -/
def dsing (k h sl sh el eh : ℕ) (ok : Bool) (dep : Acc → Acc) (s : DS) : DS :=
  (fun idx fE fS => ⟨s.ok && ok && Nat.blt s.prev idx && Nat.beq (Nat.beq fE 0).toNat (Nat.beq fS 0).toNat && Nat.blt eh 17592186044416 && Nat.blt eh (sl +' TU),
      idx, s.X +' 1 <<' idx, s.RG +' rgp sl sh el eh (idx +' (fE +' fS <<' 3) <<' 14 +' rf h 22 27 <<' 20) <<' (224 *' k), cond (Nat.beq fE 0) (dep s.A) s.A,
      s.nE +' cond (Nat.beq fE 0) 0 1, s.nS +' cond (Nat.beq fS 0) 0 1⟩) (rf h 0 14) (rf h 16 3) (rf h 19 3)
def dtan (tab : ℕ) (b : Box) (C : Cell) (F : Fmt) (k h : ℕ) (s : DS) : DS :=
  (fun t => (fun r => (fun sl sh el eh => dsing k h sl sh el eh (t.ok && rtsOK t r && Nat.ble (t.df +' r.hm +' 1) t.fc) (utan F false t r) s)
      (t.fc -' t.df -' r.hm -' 1) (t.fc +' t.df -' r.hl) (t.fc -' t.df +' r.hl) (t.fc +' t.df +' r.hm +' 1)) (rts t)) (tan tab b C (rf h 0 14) (rf h 49 13))
def dcru2 (tab : ℕ) (b : Box) (C : Cell) (F : Fmt) (k h : ℕ) (inn : Bool) (s : DS) : DS :=
  (fun idx ol il ir or => (fun sl eh => (fun sh el =>
    dsing k h sl sh el eh (Nat.blt ol or && Nat.blt or (ol +' NA) && outside tab b C idx ol && sideOK tab b C idx 0 ol && outside tab b C idx or && sideOK tab b C idx 1 or &&
        cond inn (Nat.ble ol il && Nat.ble il ir && Nat.ble ir or && inside tab b C idx il && inside tab b C idx ir) true) (ucrude F false sl sh el eh) s)
      (cond inn (il *' STEP) eh) (cond inn (ir *' STEP) sl)) (ol *' STEP) (or *' STEP))
    (rf h 0 14) (rf h 49 13) (rf h 62 13) (rf h 75 13) (rf h 88 13)
def dreg2 (tab : ℕ) (b : Box) (C : Cell) (F : Fmt) (k h : ℕ) (s : DS) : DS :=
  (fun s' => ⟨s'.ok, s'.prev, s'.X, s'.RG +' 1 <<' (224 *' k +' 223), s'.A, s'.nE, s'.nS⟩) (dreg tab b C F k h s)
def dstep2 (tab : ℕ) (b : Box) (C : Cell) (F : Fmt) (k h : ℕ) (s : DS) : DS :=
  (fun kd => cond (Nat.beq kd 1) (dreg2 tab b C F k h s) (cond (Nat.beq kd 0) (dtan tab b C F k h s) (dcru2 tab b C F k h (Nat.beq kd 2) s))) (rf h 14 2)
def disks2 (tab : ℕ) (b : Box) (C : Cell) (F : Fmt) (H : ℕ) : ℕ → ℕ → DS → DS
  | 0, _, s => s
  | fuel + 1, k, s => disks2 tab b C F H fuel (k +' 1) (dstep2 tab b C F k (rf H (320 *' k) 320) s)

/-- One pair; `ha`, `hb` disk records. If the end of `a` and the start of `b` cancel, the lens is replaced by the gap `[end of a, start of b]`; a swallowed arc cancels its lens. -/
def pair2 (F : Fmt) (d ha hb ea eb ua ub : ℕ) (s : PS) : PS :=
  (fun sla sha ela eha slb shb elb ehb c1 c1' c2 c2' =>
    (fun ok rr => cond (c1 || c1' || c2 || c2')
      (cond (c1 && c1' && !c2 && !c2')
        ⟨ok && Nat.ble sha slb && Nat.ble eha elb && (rr || Nat.ble shb ela), (fun A => cond (Nat.ble shb ela) A (ugap F true (rf ha 174 125) (rf hb 49 125) ela eha slb shb ua ub A))
            (cond (Nat.beq ub 0) (cond (Nat.beq ua 0) s.A (s.A.turn true)) (s.A.turn false)), s.nc +' 1⟩
        (cond (c2 && c2' && !c1 && !c1')
          ⟨ok && Nat.ble shb sla && Nat.ble ehb ela && (rr || Nat.ble sha elb), (fun A => cond (Nat.ble sha elb) A (ugap F true (rf hb 174 125) (rf ha 49 125) elb ehb sla sha ub ua A))
              (cond (Nat.beq ua 0) (cond (Nat.beq ub 0) s.A (s.A.turn true)) (s.A.turn false)), s.nc +' 1⟩
          (cond (c1 && c2' && !c1' && !c2) ⟨ok && Nat.ble shb sla && Nat.ble eha elb, s.A, s.nc +' 1⟩
            ⟨ok && (c1' && c2 && !c1 && !c2') && Nat.ble sha slb && Nat.ble ehb ela, s.A, s.nc +' 1⟩)))
      (cond (Nat.ble eha slb || Nat.ble ehb sla) ⟨ok, s.A, s.nc⟩
        (cond (rr && Nat.ble sha slb && Nat.ble eha elb) ⟨ok, ugap F true (rf hb 49 125) (rf ha 174 125) slb shb ela eha ub ua s.A, s.nc⟩
          (cond (rr && Nat.ble shb sla && Nat.ble ehb ela) ⟨ok, ugap F true (rf ha 49 125) (rf hb 174 125) sla sha elb ehb ua ub s.A, s.nc⟩
            ⟨ok, ucrude F true (nmax sla slb) (nmax sha shb) (nmin ela elb) (nmin eha ehb) s.A, s.nc⟩))))
    (s.ok && Nat.blt ehb (sla +' TU) && Nat.blt eha (slb +' TU)) (Nat.beq (rf ea 223 1) 1 && Nat.beq (rf eb 223 1) 1))
  (rf ea 0 44 +' ua) (rf ea 44 44 +' ua) (rf ea 88 44 +' ua) (rf ea 132 44 +' ua) (rf eb 0 44 +' ub) (rf eb 44 44 +' ub) (rf eb 88 44 +' ub) (rf eb 132 44 +' ub)
  (Nat.beq (rf ea 190 3) (d +' 1)) (Nat.beq (rf eb 193 3) (d +' 4)) (Nat.beq (rf eb 190 3) (d +' 4)) (Nat.beq (rf ea 193 3) (d +' 1))
def pairT2 (F : Fmt) (d ha hb ea eb : ℕ) (s : PS) : PS :=
  (fun ca cb => cond (Nat.blt (cb +' TU) ca) (pair2 F d ha hb ea eb 0 TU s) (cond (Nat.blt (ca +' TU) cb) (pair2 F d ha hb ea eb TU 0 s) (pair2 F d ha hb ea eb 0 0 s)))
    (rf ea 0 44 +' rf ea 132 44) (rf eb 0 44 +' rf eb 132 44)
def pstep2 (F : Fmt) (H X RG d idxb kb ha ea : ℕ) (s : PS) : PS :=
  cond (Nat.beq (rf X idxb 1) 0) s
    ((fun eb => (fun s' => ⟨s'.ok && Nat.beq (rf eb 176 14) idxb, s'.A, s'.nc⟩) (pairT2 F d ha (rf H (320 *' kb) 320) ea eb s)) (rf RG (224 *' kb) 224))
def pairs2 (F : Fmt) (H X RG : ℕ) : ℕ → ℕ → PS → PS
  | 0, _, s => s
  | fuel + 1, k, s => pairs2 F H X RG fuel (k +' 1)
      ((fun ea ha => (fun idx => pstep2 F H X RG 2 (idx -' 127) (rf ea 214 9) ha ea (pstep2 F H X RG 1 (idx +' 128) (rf ea 205 9) ha ea (pstep2 F H X RG 0 (idx +' 1) (rf ea 196 9) ha ea s)))
        (rf ea 176 14)) (rf RG (224 *' k) 224) (rf H (320 *' k) 320))

def pass1' (tab : ℕ) (b : Box) (C : Cell) (F : Fmt) (H : RegH) : DS := disks2 tab b C F H.recs H.cnt 0 ⟨true, 0, 0, 0, Acc.zero, 0, 0⟩
def pass2' (F : Fmt) (H : RegH) (s : DS) : PS := pairs2 F H.recs s.X s.RG H.cnt 0 ⟨true, s.A, 0⟩
/-- minus the number of full tiles, as a string: the runs before starts and ends, in any order -/
def runD (F : Fmt) (A : Acc) : ℕ :=
  cond (Nat.ble A.Rp A.Rm) (((A.Rm -' A.Rp) /' (1 <<' F.w -' 1)) %' F.BN) (F.BN -' ((A.Rp -' A.Rm) /' (1 <<' F.w -' 1)) %' F.BN)
def runOK (F : Fmt) (A : Acc) : Bool := Nat.beq ((adist A.Rm A.Rp) %' (1 <<' F.w -' 1)) 0
def finish2 (F : Fmt) (A : Acc) : S4 :=
  (fun D => (fun x0 x1 => (fun y0 y1 => (fun c0 c1 => ⟨y0 -' c0, y1 -' c1, A.DL %' F.BN, A.RS %' F.BN +' cutLo F x0 +' cutLo F x1 +' c0 +' c1⟩) (cutHi F y0) (cutHi F y1))
      (clampLo F x0) (clampLo F x1)) (digits F D A.Cp A.Cm A.U0 A.V0) (digits F D A.Cp A.Cm A.U1 A.V1)) (runD F A)
/-- as `regionOK`, with the better units; with hints without any lattice point: nothing is claimed -/
def region2OK (tab : ℕ) (b : Box) (C : Cell) (F : Fmt) (AN : ℕ) (H : RegH) : Bool :=
  cond (Nat.beq (H.cnt +' H.cnt') 0) true (
  (fun s => (fun t => (fun q => s.ok && t.ok && q.1 && Nat.beq (Nat.lor s.X q.2) AN && Nat.beq s.nE t.nc && Nat.beq s.nS t.nc &&
      runOK F t.A)
    (noarcs b C H.recs' H.cnt' 0 0)) (pass2' F H s)) (pass1' tab b C F H))
def region2 (tab : ℕ) (b : Box) (C : Cell) (F : Fmt) (H : RegH) : S4 :=
  cond (Nat.beq (H.cnt +' H.cnt') 0) (S4.triv F) (finish2 F (pass2' F H (pass1' tab b C F H)).A)
end SigmaFifteen.Num
