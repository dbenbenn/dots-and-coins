import Solutions.Sigma15.StoU
import Std.Data.HashSet
/-!
# Files of pairs with one kept side: the program

A file has a list `K` of sides whose strings are kept, packed, and chunks (`Chunk`) of sides of the other distance. The strings of a chunk are computed, meet all the kept ones that they need, and are
dropped (`runK`). So the memory is that of the kept side and of one chunk, and every string is computed once. The kept side is that of the first distance (`kx = true`) or of the second.
A packed cell (`Pk`) is a function that gives the cell again, from its strings; they are compared when they are packed (`pkS`), otherwise they are kept as they are.
-/
set_option autoImplicit false
namespace SigmaFifteen.Sto
open Sx Num
open Pr (Setup XCell YCell Sp XS YS)
/-! ## Packed strings
Not the transforms but the strings are packed, 2 bytes for a number (4 if an array has numbers that are too large); the transforms are computed again for every use, about a twentieth of the
work for a cell. Only the arrays that the cells of a side need are kept (`eX`, `eY`). -/
deriving instance DecidableEq for Pr.Str
structure Pk (β : Type) where
  get : Unit → β
def eX (s : Pr.Str) : Pr.Str := ⟨s.m0, s.m1, s.dl, s.rs, s.up, s.st, #[], #[], #[], #[], s.w, #[]⟩
def eY (s : Pr.Str) : Pr.Str := ⟨s.m0, s.m1, s.dl, s.rs, #[], #[], s.ec, s.eh, s.u, s.g, #[], s.wt⟩
@[inline] def p16 (b : ByteArray) (x : Nat) : ByteArray := (b.push x.toUInt8).push (x >>> 8).toUInt8
@[inline] def g16 (b : ByteArray) (i : Nat) : Nat := (b.get! i).toNat + 256 * (b.get! (i + 1)).toNat
/-- an array: its length, bytes per number, the numbers with an offset -/
def puA (b : ByteArray) (a : Array Int) : ByteArray :=
  if a.all fun x => decide (-32768 ≤ x) && decide (x < 32768) then a.foldl (fun b x => p16 b (x + 32768).toNat) ((p16 b a.size).push 2)
  else a.foldl (fun b x => let y := (x + 2147483648).toNat; p16 (p16 b (y % 65536)) (y / 65536)) ((p16 b a.size).push 4)
def gu2 (b : ByteArray) : Nat → Nat → Array Int → Array Int
  | 0, _, a => a
  | k + 1, i, a => gu2 b k (i + 2) (a.push ((g16 b i : Int) - 32768))
def gu4 (b : ByteArray) : Nat → Nat → Array Int → Array Int
  | 0, _, a => a
  | k + 1, i, a => gu4 b k (i + 4) (a.push (((g16 b i + 65536 * g16 b (i + 2) : Nat) : Int) - 2147483648))
def guA (b : ByteArray) : StateM Nat (Array Int) := fun i =>
  let n := g16 b i; if b.get! (i + 2) = 2 then (gu2 b n (i + 3) (Array.emptyWithCapacity n), i + 3 + 2 * n) else (gu4 b n (i + 3) (Array.emptyWithCapacity n), i + 3 + 4 * n)
def puStr (b : ByteArray) (s : Pr.Str) : ByteArray := puA (puA (puA (puA (puA (puA (puA (puA (puA (puA (puA (puA b s.m0) s.m1) s.dl) s.rs) s.up) s.st) s.ec) s.eh) s.u) s.g) s.w) s.wt
def guStr (b : ByteArray) : StateM Nat Pr.Str := do
  return ⟨← guA b, ← guA b, ← guA b, ← guA b, ← guA b, ← guA b, ← guA b, ← guA b, ← guA b, ← guA b, ← guA b, ← guA b⟩
def guSs (b : ByteArray) : Nat → Nat → Array Pr.Str → Array Pr.Str
  | 0, _, a => a
  | k + 1, i, a => let r := guStr b i; guSs b k r.2 (a.push r.1)
@[noinline] def mkPk {β : Type} (g : Array Pr.Str → β) (m : Nat) (b : ByteArray) : Pk β := ⟨fun _ => g (guSs b m 0 (Array.emptyWithCapacity m))⟩
/-- `g S`, from the packed arrays `e` of the strings -/
@[noinline] def pkS {β : Type} (e : Pr.Str → Pr.Str) (g : Array Pr.Str → β) (S : Array Pr.Str) : Pk β :=
  let T := S.map e; let b := T.foldl puStr ByteArray.empty
  if guSs b T.size 0 (Array.emptyWithCapacity T.size) = T then mkPk g T.size b else ⟨fun _ => g S⟩
/-- `cellX`, packed -/
def cellXK (Z : Setup) (E : Env) (tb : Tb) (c : Cl) : Option (Pk (XCell × Int × Int)) :=
  let n := 2 ^ Z.P.k
  match fineS E.tab tb (E.K * n) E.B c E.oX with
  | none => none
  | some F => match cellF n E.K Z.U (keysB E.B) F E.R with
    | none => none
    | some S =>
      let q := (capS E.n1 E.n2 E.ns Z.ku E.V1 E.Kn n E.K Z.U F (keysB E.B) false, capS E.n1 E.n2 E.ns Z.ku E.V1 E.Kn n E.K Z.U F (keysB E.B) true)
      some (pkS eX (fun S => (Z.x S, q)) S)
/-- `cellY`, packed -/
def cellYK (Z : Setup) (E : Env) (tb : Tb) (c : Cl) : Option (Pk YCell) :=
  let n := 2 ^ Z.P.k
  match fineS E.tab tb (E.K * n) E.B' c E.oY with
  | none => none
  | some F => match cellF n E.K Z.U (keysB E.B') F E.R' with
    | none => none
    | some S => some (pkS eY Z.y S)
/-- `sidesP` with packed cells -/
def sidesK {α : Type} (f : Cl → Option (Pk α)) (S : List (List SideC)) : Option (List (List (SideC × Pk α))) :=
  seqL (S.map fun s => s.map fun c => Task.spawn fun _ => (f c.c).map fun x => (c, x))
def load {α : Type} (l : List (SideC × Pk α)) : List (SideC × α) := l.map fun c => (c.1, c.2.get ())

/-! ## The file -/
/-- sides that go through the file together; the rectangles in groups with the same kept side, one task for each group; cells, strips, corner that it covers -/
structure Chunk where
  V : List Side
  J : List (List (Nat × Nat))
  C : List (Nat × Nat)
  S : List Nat
  co : Bool
namespace Chunk
variable (kx : Bool) (K : List Side) (c : Chunk)
def X : List Side := match kx with | true => K | false => c.V
def Y : List Side := match kx with | true => c.V | false => K
end Chunk
/-- the kept strings: of the second distances, or of the first -/
structure Kept where
  y : Option (List (List (SideC × Pk YCell)))
  x : Option (List (List (SideC × Pk (XCell × Int × Int))))
def kept (kx : Bool) (Z : Setup) (E : Env) (Y : Array Nat) (K : List Side) : Kept := match kx with
  | true => ⟨none, sidesK (cellXK Z E (Tb.of E.tab)) (K.map (Side.cells Y))⟩
  | false => ⟨sidesK (cellYK Z E (Tb.of E.tab)) (K.map (Side.cells Y)), none⟩
/-- `rowU` with the strings of the two sides -/
def rowS (Q : Tab) (Z : Setup) (o o' kd : Nat) (F : Num.Fmt) (XS YS : Array Side) (x : Option (List (SideC × XCell × Int × Int))) (y : Option (List (SideC × YCell))) (p : Nat × Nat) : ByteArray × Bool :=
  match x, y with
  | some X, some Y =>
    if X.any fun c => Y.any fun d => !Pr.rangeOK Z.P c.2.1 d.2 then (ByteArray.empty, false) else
    let P := prods Z X Y
    let b := encRow (ByteArray.emptyWithCapacity 1092) (needT Z o' kd (rct Q o Z.ku kd Z.P.k XS[p.1]! YS[p.2]!) P)
    (b, oneT (withRow Q b) Z o o' kd F XS[p.1]! YS[p.2]! P)
  | _, _ => (ByteArray.empty, false)
/-! Products of a group of rectangles with a common kept side. One kept cell is unpacked at a time and meets all cells of the other sides; the products then refer to cells without their
strings (`sX`, `sY`), so that nothing holds these any longer. -/
def sX (x : XCell) : XCell := ⟨[], x.b⟩
def sY (y : YCell) : YCell := ⟨[], y.b⟩
def ptsY (Z : Setup) : List (SideC × Pk YCell) → List (List (SideC × XCell × Int × Int)) → List PT
  | [], xs => xs.map fun X => X.map fun c => ((c.1, sX c.2.1, c.2.2), [])
  | d :: D, xs =>
    let y := d.2.get (); let q := (d.1, sY y); let T := xs.map fun X => X.map fun c => Z.t c.2.1 y
    List.zipWith (List.zipWith fun t c => (c.1, (q, t) :: c.2)) T (ptsY Z D xs)
def ptsX (Z : Setup) : List (SideC × Pk (XCell × Int × Int)) → List (List (SideC × YCell)) → List PT
  | [], ys => ys.map fun _ => []
  | c :: D, ys =>
    let x := c.2.get (); let q := (c.1, sX x.1, x.2); let T := ys.map fun Y => (q, Y.map fun d => ((d.1, sY d.2), Z.t x.1 d.2))
    List.zipWith (fun t P => t :: P) T (ptsX Z D ys)
/-- `rowS` with the products -/
def rowP (Q : Tab) (Z : Setup) (o o' kd : Nat) (F : Num.Fmt) (XS YS : Array Side) (p : Nat × Nat) (P : PT) : ByteArray × Bool :=
  if P.any fun c => c.2.any fun d => !Pr.rangeOK Z.P c.1.2.1 d.1.2 then (ByteArray.empty, false) else
  let b := encRow (ByteArray.emptyWithCapacity 1092) (needT Z o' kd (rct Q o Z.ku kd Z.P.k XS[p.1]! YS[p.2]!) P)
  (b, oneT (withRow Q b) Z o o' kd F XS[p.1]! YS[p.2]! P)
def grpY (Q : Tab) (Z : Setup) (o o' kd : Nat) (F : Num.Fmt) (XS YS : Array Side) (A : Array (List (SideC × XCell × Int × Int))) (B : Array (List (SideC × Pk YCell))) (g : List (Nat × Nat)) : List (ByteArray × Bool) :=
  let k := (g.headD (0, 0)).2
  if g.all fun p => Nat.beq p.2 k && A[p.1]?.isSome && B[k]?.isSome then
    List.zipWith (rowP Q Z o o' kd F XS YS) g (ptsY Z (B[k]?.getD []) (g.map fun p => A[p.1]?.getD []))
  else g.map fun p => rowS Q Z o o' kd F XS YS A[p.1]? (B[p.2]?.map load) p
def grpX (Q : Tab) (Z : Setup) (o o' kd : Nat) (F : Num.Fmt) (XS YS : Array Side) (A : Array (List (SideC × Pk (XCell × Int × Int)))) (B : Array (List (SideC × YCell))) (g : List (Nat × Nat)) : List (ByteArray × Bool) :=
  let k := (g.headD (0, 0)).1
  if g.all fun p => Nat.beq p.1 k && B[p.2]?.isSome && A[k]?.isSome then
    List.zipWith (rowP Q Z o o' kd F XS YS) g (ptsX Z (A[k]?.getD []) (g.map fun p => B[p.2]?.getD []))
  else g.map fun p => rowS Q Z o o' kd F XS YS (A[p.1]?.map load) B[p.2]? p
/-- the rows of a chunk, in the order of its rectangles -/
def runK (kx : Bool) (Q : Tab) (Z : Setup) (E : Env) (o kd : Nat) (K : List Side) (B : Kept) (c : Chunk) : List (ByteArray × Bool) :=
  let w := payOf Z E (c.X kx K) (c.Y kx K); let F := mkFmtS (2 ^ Z.P.k) 64; let XA := (c.X kx K).toArray; let YA := (c.Y kx K).toArray
  match kx with
  | false =>
    let A := ((strX Z E Q.Y c.V).getD []).toArray; let B := (B.y.getD []).toArray
    ((c.J.map fun g => Task.spawn fun _ => grpY Q Z o (o + w.c' + w.c) kd F XA YA A B g).map Task.get).flatten
  | true =>
    let A := (B.x.getD []).toArray; let B := ((strY Z E Q.Y c.V).getD []).toArray
    ((c.J.map fun g => Task.spawn fun _ => grpX Q Z o (o + w.c' + w.c) kd F XA YA A B g).map Task.get).flatten
def runF (kx : Bool) (Q : Tab) (Z : Setup) (E : Env) (o kd : Nat) (K : List Side) (B : Kept) (L : List Chunk) : List (ByteArray × Bool) := (L.map (runK kx Q Z E o kd K B)).flatten
/-- the parts of the rows of `runF` -/
def keysF (kx : Bool) (K : List Side) (L : List Chunk) : List RK := L.flatMap fun c => let XA := (c.X kx K).toArray; let YA := (c.Y kx K).toArray; c.J.flatten.map (keyU XA YA)
/-- the parts of a list of rectangles, with the marks of the sides below the first node -/
def keyZ (XS YS : List Side) (J : List (Nat × Nat)) : List (RK × Bool × Bool) :=
  let XA := XS.toArray; let YA := YS.toArray; J.map fun p => let X := XA[p.1]!; let Y := YA[p.2]!; ((X.c, Y.c, X.a, Y.a), X.z, Y.z)
/-- the parts of the chunks that do not list cells or strips -/
def partsF (kx : Bool) (K : List Side) (L : List Chunk) : List (RK × Bool × Bool) := L.flatMap fun c => if c.C.isEmpty && c.S.isEmpty then keyZ (c.X kx K) (c.Y kx K) c.J.flatten else []
/-- the parts `K` cover the cells `C` and the strips `S` -/
def covK (sp : Nat → Nat → Nat) (K : List (RK × Bool × Bool)) (C : List (Nat × Nat)) (S : List Nat) : Bool :=
  let H := Std.HashSet.ofList K
  C.all (fun c => let n := sp c.1 c.2; (List.range n).all fun a => (List.range n).all fun b => (Nat.beq c.1 c.2 && Nat.blt a b) || H.contains ((c.1, c.2, a, b), false, false)) &&
  S.all fun c => (List.range (sp c 0)).all fun a => H.contains ((c, 0, a, 0), false, true)
/-- what does not depend on the values of the table: every chunk, and the cells `D` and strips `DS` that several chunks cover together -/
def globF (kx : Bool) (Q : Tab) (Z : Setup) (E : Env) (K : List Side) (L : List Chunk) (D : List (Nat × Nat)) (DS : List Nat) : Bool :=
  (L.map fun c => Task.spawn fun _ => glob Q Z E (c.X kx K) (c.Y kx K) c.J.flatten c.C c.S c.co).all Task.get && covK Q.sp (partsF kx K L) D DS
/-- the stored rows are not above the raises of `Q` for the parts `ks` -/
def leK (d : Array (Thunk ByteArray)) (Q : Tab) (ks : List RK) : Bool :=
  let R : Rows := ⟨#[], Std.HashMap.emptyWithCapacity 0, d⟩; let ks := ks.toArray
  ((List.range (ks.size / 64 + 1)).map fun i => Task.spawn fun _ => (List.range 64).all fun j => match ks[64 * i + j]? with
    | none => true
    | some k => (List.range 1024).all fun t => Nat.ble (R.val (64 * i + j) t) (Q.rz k.1 k.2.1 k.2.2.1 k.2.2.2 t)).all Task.get
/-- keys and rows of a file, as `writeU` -/
def writeK (f : String) (ks : List RK) (U : List (ByteArray × Bool)) : IO Unit := do
  let bad := (ks.zip U).filter fun x => !x.2.2
  if !bad.isEmpty || ks.length != U.length then throw (IO.userError s!"refused: {bad.length} of {ks.length} rectangles, parts {(bad.take 20).map fun x => x.1}")
  IO.FS.writeBinFile (f ++ ".key") (ks.foldl (fun b k => pushW 2 k.2.2.2.toUInt64 (pushW 2 k.2.2.1.toUInt64 (pushW 2 k.2.1.toUInt64 (pushW 2 k.1.toUInt64 b)))) ByteArray.empty)
  IO.FS.writeBinFile (f ++ ".row") (U.foldl (fun b x => b ++ x.1) (ByteArray.emptyWithCapacity (1092 * ks.length)))
/-! ## The data of a file as a string of numbers -/
def nums (s : String) : Array Nat :=
  (s.toUTF8.foldl (fun (z : Array Nat × Nat × Bool) x => if x = 32 then (if z.2.2 then z.1.push z.2.1 else z.1, 0, false) else (z.1, 10 * z.2.1 + (x.toNat - 48), true)) (#[], 0, false)).1
abbrev Rd := StateM Nat
def rdN (a : Array Nat) : Rd Nat := fun i => (a.getD i 0, i + 1)
/-- a list with its length in front -/
def rdL {β : Type} (a : Array Nat) (f : Rd β) : Rd (List β) := do let n ← rdN a; (List.range n).mapM fun _ => f
def rdP (a : Array Nat) : Rd (Nat × Nat) := do return (← rdN a, ← rdN a)
def rdS (a : Array Nat) : Rd Side := do return { c := ← rdN a, a := ← rdN a, s := ← rdN a, z := (← rdN a) != 0, b := ← rdN a, e := ← rdL a (rdN a) }
def rdC (a : Array Nat) : Rd Chunk := do return { V := ← rdL a (rdS a), J := ← rdL a (rdL a (rdP a)), C := ← rdL a (rdP a), S := ← rdL a (rdN a), co := (← rdN a) != 0 }
structure Fil where
  K : List Side
  L : List Chunk
  D : List (Nat × Nat)
  DS : List Nat
/-- kept sides, chunks, cells and strips covered by several chunks -/
def rdF (s : String) : Fil := let a := nums s; ((do return { K := ← rdL a (rdS a), L := ← rdL a (rdC a), D := ← rdL a (rdP a), DS := ← rdL a (rdN a) } : Rd Fil) 0).1
end SigmaFifteen.Sto
