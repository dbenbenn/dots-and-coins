import Solutions.Sigma15.StoQ
import Solutions.Sigma15.StoR
import Solutions.Sigma15.SxPRun
import Solutions.Sigma15.NumX
/-!
# Files of pairs: the program

`XS`, `YS` are sides: a part `a` of a cell `c` of the table (or the strip below the first node), cut into cells of distances at multiples of 1/256.
The tables at the corners of the rectangles are made from the stored table (`corners`; nothing is proved of them), then `Tab.dom` compares them with it, and `runManyC` with the computed bound.
-/
set_option autoImplicit false
namespace SigmaFifteen.Sto
open Sx Num
open Pr (Setup)
structure Side where
  c : Nat
  a : Nat
  /-- number of parts of the cell -/
  s : Nat
  /-- the strip below the first node -/
  z : Bool
  /-- where the computation of a strip begins, unit `2^-28` (`StoY2`; not used for other sides) -/
  b : Nat
  /-- where the cells of distances end, units `1 / 256`, first `0`, last `256` -/
  e : List Nat
deriving Inhabited
namespace Side
variable (Y : Array Nat) (S : Side)
/-- begin, width, step: a multiple of 16, so that `strCK` can halve a cell between any two of the 257 ends into 2, 4 or 8 parts; the last cell reaches at most 1.5e-5 beyond the side.
Sides of a width of at most 1e-6 (next to the touching distances) have the step 1: beyond the side the table is extrapolated, from 24 units to 4096 that cost up to 2.2 in `T` -/
def R : Nat := if S.z then 0 else Y[S.c]! + S.a * (Y[S.c + 1]! - Y[S.c]!) / S.s
def w : Nat := if S.z then Y[0]! else (Y[S.c + 1]! - Y[S.c]!) / S.s
def u : Nat := if S.w Y ≤ 256 then 1 else (S.w Y + 4095) / 4096 * 16
/-- where the computation begins, and its step (a multiple of 16): a strip begins at `b` and reaches as far as `[0, 256 u]` -/
def r0 : Nat := if S.z then S.b else S.R Y
def st : Nat := if S.z then (256 * S.u Y - S.b + 4095) / 4096 * 16 else S.u Y
def cells : List SideC := let R := S.r0 Y; let h := S.st Y
  (S.e.zip S.e.tail).map fun x => ⟨x.1, x.2, ⟨mkCell (R + (x.1 + x.2) * h / 2) ((x.2 - x.1) * h / 2), none⟩⟩
end Side
/-- number with the lanes `f 0`, .., `f (2^k - 1)`; shift `64 i` -/
def pack (f : Array Nat) : Nat → Nat → Nat
  | 0, i => f[i]!
  | k + 1, i => pack f k i + pack f k (i + 2 ^ k) <<< (64 * 2 ^ k)
/-- **tables at the corners**, `n = 2^k` angle cells: the nodal values of `Q`, lowered or raised by the least room of the two neighboring angle cells (nothing is proved) -/
def corners (Q : Tab) (o ku kd k : Nat) (X Y : Side) : Nat × Nat × Nat × Nat :=
  let n := 2 ^ k; let s := Q.sp X.c Y.c
  let co := fun (S : Side) (e : Nat) => if S.z then 0 else S.a + e
  let tw := fun k l t : Nat => Q.tv (max k l) (min k l) t
  let tt := fun (e e' : Nat) => let al := co X e; let be := co Y e'
    (Array.range 1025).map fun t => (s - al) * (s - be) * tw X.c Y.c t + (s - al) * be * tw X.c (Y.c + 1) t + al * (s - be) * tw (X.c + 1) Y.c t + al * be * tw (X.c + 1) (Y.c + 1) t
  let T := #[tt 0 0, tt 0 1, tt 1 0, tt 1 1]
  let r := (Array.range 1024).map fun t => 2 * s * s * Q.rz X.c Y.c X.a Y.a t
  let q := if n ≤ 2048 then 2048 / n else n / 2048
  -- node values and room, times `q`
  let nv : Array (Array Nat) := T.map fun A => (Array.range (n / 2 + 1)).map fun k => if n ≤ 2048 then q * A[q * k]! else let t := min 1023 (k / q); let e := k - q * t; (q - e) * A[t]! + e * A[t + 1]!
  let d : Array Int := (Array.range (n / 2)).map fun k => if n ≤ 2048 then
      T.foldl (fun z A => (List.range q).foldl (fun (z : Int) j => let t := q * k + j; let a : Int := (A[q * k]! : Nat); let b : Int := (A[q * k + q]! : Nat)
        let r : Int := (q * r[t]! : Nat)
        min z (min ((q * A[t]! : Nat) + r - ((q - j) * a + j * b)) ((q * A[t + 1]! : Nat) + r - ((q - j - 1) * a + (j + 1) * b)))) z) (q * r[q * k]! : Nat)
    else (q * r[k / q]! : Nat)
  let g : Array (Array Int) := nv.map fun A => (Array.range (n / 2 + 1)).map fun k => (A[k]! : Nat) + min d[k - 1]! d[min k (n / 2 - 1)]!
  let wx := X.w Q.Y; let wy := Y.w Q.Y; let U := 256 * X.u Q.Y; let W := 256 * Y.u Q.Y
  let D := s * s * q * wx * wy; let c := 60000 * ku * D
  let lane := fun (x0 x1 y0 y1 : Int) => pack ((Array.range n).map fun k => let k := min k (n - k)
    let v := y0 * (x0 * (g[0]!)[k]! + x1 * (g[2]!)[k]!) + y1 * (x0 * (g[1]!)[k]! + x1 * (g[3]!)[k]!) - 2 * Q.oT * D
    ((v * 72057594037927936 * kd * n + o * c) / (c * 65536)).toNat) k 0
  (lane wx 0 wy 0, lane wx 0 (wy - W) W, lane (wx - U) U wy 0, lane (wx - U) U (wy - W) W)
def rct (Q : Tab) (o ku kd k : Nat) (X Y : Side) : Rct := let V := corners Q o ku kd k X Y
  { c := X.c, c' := Y.c, a := X.a, b := Y.a, zp := X.z, zq := Y.z, R := X.R Q.Y, u := X.u Q.Y, S := Y.R Q.Y, v := Y.u Q.Y
    X0 := 0, X1 := X.w Q.Y, Y0 := 0, Y1 := Y.w Q.Y, n := 2 ^ k, V00 := V.1, V01 := V.2.1, V10 := V.2.2.1, V11 := V.2.2.2 }
/-- a rectangle by the numbers of its sides -/
structure Jb where
  i : Nat
  j : Nat
  r : Rct
def Jb.rc (J : Jb) : RectC := ⟨J.i, J.j, J.r.V00, J.r.V01, J.r.V10, J.r.V11⟩
def jbs (Q : Tab) (o ku kd k : Nat) (XS YS : Array Side) (J : List (Nat × Nat)) : List Jb := J.map fun p => ⟨p.1, p.2, rct Q o ku kd k XS[p.1]! YS[p.2]!⟩
/-! copies of `cellRC`, `covB`, `BC.at`, `tabBV` (`NumGridS`, `NumBlkS`), so that the machine code needs no Mathlib; equal by `rfl` (`StoH`) -/
def rcP (rc rho : ℕ) : Bool := Nat.ble 1 rho && Nat.ble rho 134217728 && Nat.ble (rho +' 1) rc && Nat.ble (rc +' rho) 16106127360
def covP : List SideC → ℕ → Bool
  | [], a => Nat.ble 256 a
  | c :: L, a => Nat.ble c.a a && covP L c.b
def atP (R u : ℕ) (c : SideC) : Bool := Nat.beq c.c.C.rl (R +' c.a *' u) && Nat.beq c.c.C.rp (R +' c.b *' u) && Nat.blt c.a c.b
def tabP (F : Num.Fmt) (t : ℕ) : Bool := Nat.blt t (1 <<' (64 *' F.n)) && Nat.beq ((t >>' 46) &' (262143 *' F.J)) 0
def sideChk (Y : Array Nat) (S : Side) : Bool := let L := S.cells Y; let R := S.r0 Y; let h := S.st Y
  covP L 0 && L.all (atP R (S.st Y)) && L.all (fun s => Nat.ble s.b 256) && (S.e.zip S.e.tail).all fun x => rcP (R + (x.1 + x.2) * h / 2) ((x.2 - x.1) * h / 2)
/-- the sides fit, the tables lie below `Q`, the listed cells and strips are covered -/
def fitB (Q : Tab) (Z : Setup) (o kd : Nat) (XS YS : List Side) (J : List Jb) (C : List (Nat × Nat)) (S : List Nat) : Bool :=
  let F := mkFmtS (2 ^ Z.P.k) 64; let l := J.map Jb.r
  XS.all (sideChk Q.Y) && YS.all (sideChk Q.Y) && J.all (fun J => tabP F J.r.V00 && tabP F J.r.V01 && tabP F J.r.V10 && tabP F J.r.V11 && Q.dom o Z.ku kd J.r) &&
  C.all (fun c => covB Q l c.1 c.2) && S.all (covZ Q l)
/-- the offset `c` pays for a strip that begins at `s1` (`StoY2.cOK2`) -/
def cOB (kb ku n c s1 : Nat) : Bool := Nat.blt 0 s1 && Nat.ble s1 134217 && Nat.ble (kb * s1 * 2 ^ 44 * 17321 * n) (60000000000 * ku * c)
/-- for the bands `1 + l / 36`: area, divided by the distance, of the points that notice a change of a small distance, unit `10^-6` (`StoZ2.Wid`, proved in `StoK`) -/
def wid : Array Nat := #[207587, 93383, 74649, 65025, 58883, 54561, 51293, 48719, 46603, 44851, 43374, 42082]
/-- the largest change of one term of the band `l` (`StoZ2.Kb`) -/
def kap (E : Env) (l : Nat) : Nat := let a := E.Kn l 0 0; let b := E.Kn l 0 1; let c := E.Kn l 1 1
  max a.natAbs (max b.natAbs (max c.natAbs (max (a - b).natAbs (b - c).natAbs)))
/-- the sum over the first bands -/
def kapS (E : Env) : Nat → Nat
  | 0 => 0
  | l + 1 => kapS E l + kap E l * wid[l]?.getD 0
/-- offsets that pay for the strips of the second and of the first distance; `kb / (10^6 kd)` bounds the change of the pair term per unit of distance -/
structure Pay where
  kb : Nat
  c : Nat
  c' : Nat
/-- the least offsets (a multiple of `2^16`) for these sides -/
def payOf (Z : Setup) (E : Env) (XS YS : List Side) : Pay :=
  let kb := kapS E (E.n1 / E.ns)
  let f := fun (S : List Side) => S.foldl (fun m s => if s.z then max m ((kb * s.b * 2 ^ 44 * 17321 * 2 ^ Z.P.k / (60000000000 * Z.ku) / 65536 + 1) * 65536) else m) 0
  ⟨kb, f YS, f XS⟩
/-- the strips: begins, tables constant along them, coefficients -/
def strB (Z : Setup) (E : Env) (w : Pay) (XS YS : List Side) (J : List Jb) : Bool :=
  XS.all (fun s => !s.z || cOB w.kb Z.ku (2 ^ Z.P.k) w.c' s.b) && YS.all (fun s => !s.z || cOB w.kb Z.ku (2 ^ Z.P.k) w.c s.b) &&
  J.all (fun j => (!j.r.zq || (Nat.beq j.r.V00 j.r.V01 && Nat.beq j.r.V10 j.r.V11)) && (!j.r.zp || (Nat.beq j.r.V00 j.r.V10 && Nat.beq j.r.V01 j.r.V11))) &&
  Nat.blt 0 E.ns && Nat.ble (kapS E (E.n1 / E.ns)) w.kb
/-- **the check of a file of pairs**: cells `C`, strips `S`, `co` the corner below the first node -/
def fileB (Q : Tab) (Z : Setup) (E : Env) (o kd : Nat) (XS YS : List Side) (J : List (Nat × Nat)) (C : List (Nat × Nat)) (S : List Nat) (co : Bool) : Bool :=
  let l := jbs Q o Z.ku kd Z.P.k XS.toArray YS.toArray J; let w := payOf Z E XS YS
  fitB Q Z o kd XS YS l C S && strB Z E w XS YS l && (!co || hasB (l.map Jb.r) 0 0 0 0 true true) &&
  runManyC Z E (o + w.c' + w.c) (XS.map (Side.cells Q.Y)) (YS.map (Side.cells Q.Y)) (l.map Jb.rc)
/-- diagnosis, not part of the proof: for every rectangle the parts `c c' a b`, (fits, largest and mean excess of the computed bound over the table, one value per angle cell, unit `10^-4` of `T`) -/
def excess (Q : Tab) (Z : Setup) (E : Env) (o kd : Nat) (XS YS : List Side) (J : List (Nat × Nat)) : List (List Nat × Bool × Int × Int) :=
  let k := Z.P.k; let n := 2 ^ k; let F := mkFmtS n 64; let l := jbs Q o Z.ku kd k XS.toArray YS.toArray J; let w := payOf Z E XS YS; let o' := o + w.c' + w.c; let tb := Tb.of E.tab
  let A := (XS.map fun X => Task.spawn fun _ => sideC (cellX Z E tb) (X.cells Q.Y)).toArray; let B := (YS.map fun X => Task.spawn fun _ => sideC (cellY Z E tb) (X.cells Q.Y)).toArray
  let ts := l.map fun j => Task.spawn fun _ =>
    let r := j.r
    let fit := tabP F r.V00 && tabP F r.V01 && tabP F r.V10 && tabP F r.V11 && Q.dom o Z.ku kd r
    let un := fun (x : Int) => x * 60000 * Z.ku * 10000 / (72057594037927936 * kd * n)
    match A[j.i]!.get, B[j.j]!.get with
    | some X, some Y =>
      let (m, t, c) := X.foldl (fun (z : Int × Int × Nat) c => Y.foldl (fun (z : Int × Int × Nat) d =>
        if !Pr.rangeOK Z.P c.2.1 d.2 then (999999999999999999999999999, z.2.1, z.2.2 + 1) else
        let l0 := Pr.ip c.1.a r.V00 r.V10; let l1 := Pr.ip c.1.a r.V01 r.V11; let h0 := Pr.ip c.1.b r.V00 r.V10; let h1 := Pr.ip c.1.b r.V01 r.V11
        let T := Z.t c.2.1 d.2
        -- need minus table at the four corners, for the products and for the cap; as in `leC` an angle cell takes one of them at both ends
        let sc := fun (x : Int) => x * 65536 / (Z.U * Z.U); let ta := fun (V i : Nat) => (((V >>> (64 * i) % 2 ^ 64 : Nat) : Int) - o') / 65536
        let v := #[(Pr.ip d.1.a l0 l1, c.2.2.1, T.1), (Pr.ip d.1.b l0 l1, c.2.2.1, T.2.1), (Pr.ip d.1.a h0 h1, c.2.2.2, T.2.2.1), (Pr.ip d.1.b h0 h1, c.2.2.2, T.2.2.2)]
        let p : Array (Int × Int) := (Array.range n).map fun i => v.foldl (fun (z : Int × Int) q => let t := ta q.1 i; (max z.1 (sc (Pr.gi q.2.2 i) - t), max z.2 (sc q.2.1 - t))) (-999999999999999999999999999, -999999999999999999999999999)
        (List.range n).foldl (fun (z : Int × Int × Nat) i => let a := p[i]!; let b := p[(i + 1) % n]!; let e := min (max a.1 b.1) (max a.2 b.2); (max z.1 e, z.2.1 + e, z.2.2 + 1)) z) z) (-999999999999999999999999999, (0 : Int), 0)
      ([r.c, r.c', r.a, r.b], fit, un m, un (t / (max c 1 : Nat)))
    | _, _ => ([r.c, r.c', r.a, r.b], fit, 9999999, 9999999)
  ts.map Task.get
/-- **the raises that this program needs** (not part of the proof; used to make the store): for every pair of sides 1024 values, one per angle step, unit `2^-16` of `T`, over the nodal part of `Q` alone; `none` if a string or a range is refused.
An angle cell takes the products or the cap at both ends, as in `leC`; the value of a step covers both ends of the angle cells that meet it, so `corners` finds enough room. -/
def needs (Q : Tab) (Z : Setup) (E : Env) (o kd : Nat) (XS YS : List Side) (J : List (Nat × Nat)) : List (Option (Array Int)) :=
  let Q := { Q with rz := fun _ _ _ _ _ => 0 }
  let k := Z.P.k; let n : Nat := 2 ^ k; let l := jbs Q o Z.ku kd k XS.toArray YS.toArray J; let w := payOf Z E XS YS; let o' := o + w.c' + w.c; let tb := Tb.of E.tab
  let A := (XS.map fun X => Task.spawn fun _ => sideC (cellX Z E tb) (X.cells Q.Y)).toArray; let B := (YS.map fun X => Task.spawn fun _ => sideC (cellY Z E tb) (X.cells Q.Y)).toArray
  let sc := fun (x : Int) => x * 65536 / (Z.U * Z.U) + 1
  let un := fun (x : Int) => x * 60000 * Z.ku * 65536 / (72057594037927936 * kd * n) + 1
  let ts := l.map fun j => Task.spawn fun _ =>
    match A[j.i]!.get, B[j.j]!.get with
    | some X, some Y =>
      if X.any fun c => Y.any fun d => !Pr.rangeOK Z.P c.2.1 d.2 then none else
      let z := X.foldl (fun (z : Array Int) c => Y.foldl (fun (z : Array Int) d =>
        let r := j.r
        let l0 := Pr.ip c.1.a r.V00 r.V10; let l1 := Pr.ip c.1.a r.V01 r.V11; let h0 := Pr.ip c.1.b r.V00 r.V10; let h1 := Pr.ip c.1.b r.V01 r.V11
        let T := Z.t c.2.1 d.2; let sp := fun t => Pr.spl 64 n t (Array.emptyWithCapacity n)
        let v := #[(sp (Pr.ip d.1.a l0 l1), sc c.2.2.1, T.1), (sp (Pr.ip d.1.b l0 l1), sc c.2.2.1, T.2.1), (sp (Pr.ip d.1.a h0 h1), sc c.2.2.2, T.2.2.1), (sp (Pr.ip d.1.b h0 h1), sc c.2.2.2, T.2.2.2)]
        let lo : Int := -1000000000000000000000000
        let ga := Pr.tab n fun i => v.foldl (fun z q => max z (sc (Pr.gi q.2.2 i) - (((q.1.getD i 0 : Nat) : Int) - o') / 65536)) lo
        let gb := Pr.tab n fun i => v.foldl (fun z q => max z (q.2.1 - (((q.1.getD i 0 : Nat) : Int) - o') / 65536)) lo
        let ch := Pr.tab n fun i => let i' := (i + 1) % n; decide (max (Pr.gi ga i) (Pr.gi ga i') ≤ max (Pr.gi gb i) (Pr.gi gb i'))
        let nd := Pr.tab n fun i => let w := fun (c : Bool) => if c then Pr.gi ga i else Pr.gi gb i; max (w (ch.getD i true)) (w (ch.getD ((i + n - 1) % n) true))
        Pr.tab n fun i => max (Pr.gi z i) (max (Pr.gi nd i) (Pr.gi nd ((i + 1) % n)))) z) (Pr.tab n fun _ => -1000000000000000000000000)
      -- both halves of the circle, then angle cells to steps
      let h := Pr.tab (n / 2) fun i => max (Pr.gi z i) (Pr.gi z (n - 1 - i))
      some (Pr.tab 1024 fun t => un (if n ≤ 2048 then Pr.gi h (t * n / 2048) else (List.range (n / 2048)).foldl (fun m e => max m (Pr.gi h (t * (n / 2048) + e))) (Pr.gi h (t * (n / 2048)))))
    | _, _ => none
  ts.map Task.get
/-- 32-bit words, two's complement, least byte first -/
def push32 (b : ByteArray) (x : Int) : ByteArray := let n := (x + 4294967296).toNat % 4294967296; pushW 4 n.toUInt64 b
/-- `needs` written to a file, 1024 words a pair; a refused pair is `2^30` everywhere -/
def writeNeeds (f : String) (l : List (Option (Array Int))) : IO Unit := IO.FS.writeBinFile f (l.foldl (fun b a => match a with
  | some a => a.foldl push32 b
  | none => (List.range 1024).foldl (fun b _ => push32 b 1073741824) b) ByteArray.empty)
end SigmaFifteen.Sto
