import Solutions.Sigma15.StoG
import Std.Data.HashMap
/-!
# Files of pairs in one pass: the program

The strings `A`, `B` of the sides are constants of a small compiled module of their own, so they are computed once. The file of pairs takes from them the raises that Lean needs
(`needsS`, nothing is proved of it), writes these with rounding (`encRow`), reads them back as a literal and checks (`fileS`) the rectangles against the table with exactly these raises
(`Rows.tab`). The result holds for every table with at least these raises (`StoO`).
-/
set_option autoImplicit false
namespace SigmaFifteen.Sto
open Sx Num
open Pr (Setup XCell YCell)
/-- the results of the tasks, `none` if one has none -/
def seqO {β : Type} : List (Task (Option β)) → Option (List β)
  | [] => some []
  | t :: L => match t.get with
    | none => none
    | some x => match seqO L with
      | none => none
      | some T => some (x :: T)
theorem seqO_side {α : Type} (f : Cl → Option α) : ∀ s : List SideC, seqO (s.map fun c => Task.spawn fun _ => (f c.c).map (Prod.mk c)) = sideC f s
  | [] => rfl
  | c :: X => by
    have ih := seqO_side f X
    have e : (Task.spawn fun _ => (f c.c).map (Prod.mk c)).get = (f c.c).map (Prod.mk c) := rfl
    rw [List.map_cons, seqO, sideC, ih, e]
    cases f c.c with
    | none => rfl
    | some x => cases sideC f X <;> rfl
def seqL {β : Type} : List (List (Task (Option β))) → Option (List (List β))
  | [] => some []
  | t :: L => match seqO t with
    | none => none
    | some x => match seqL L with
      | none => none
      | some T => some (x :: T)
/-- `sidesC`, one task for every cell of every side; all are started before the first is awaited -/
def sidesP {α : Type} (f : Cl → Option α) (XS : List (List SideC)) : Option (List (List (SideC × α))) :=
  seqL (XS.map fun s => s.map fun c => Task.spawn fun _ => (f c.c).map (Prod.mk c))
theorem sidesP_eq {α : Type} (f : Cl → Option α) : ∀ XS : List (List SideC), sidesP f XS = sidesC f XS
  | [] => rfl
  | s :: X => by
    have ih : seqL (X.map fun s => s.map fun c => Task.spawn fun _ => (f c.c).map (Prod.mk c)) = sidesC f X := sidesP_eq f X
    unfold sidesP
    rw [List.map_cons, seqL, sidesC, ih, seqO_side]
    cases sideC f s with
    | none => rfl
    | some x => cases sidesC f X <;> rfl
abbrev StrX := Option (List (List (SideC × XCell × Int × Int)))
abbrev StrY := Option (List (List (SideC × YCell)))
/-- the strings of the first and of the second distances -/
def strX (Z : Setup) (E : Env) (Y : Array Nat) (XS : List Side) : StrX := sidesP (cellX Z E (Tb.of E.tab)) (XS.map (Side.cells Y))
def strY (Z : Setup) (E : Env) (Y : Array Nat) (YS : List Side) : StrY := sidesP (cellY Z E (Tb.of E.tab)) (YS.map (Side.cells Y))

/-! ## Raises of a file -/
/-- a part `(c, c', a, b)` -/
abbrev RK := Nat × Nat × Nat × Nat
/-- a row of 1024 raises (unit `2^-16`, for `T / 2`) in the format of `Raw`, 64 blocks: 1092 bytes -/
def encRow (b : ByteArray) (v : Array Nat) : ByteArray :=
  let mn := v.foldl min 268435455; let mx := v.foldl max 0; let bs := mn / 16; let fac := max 1 ((mx - bs * 16 + 254) / 255)
  let q := v.map fun x => (x - bs * 16 + (fac - 1)) / fac
  let b := pushW 2 fac.toUInt64 (pushW 2 bs.toUInt64 b)
  let b := (List.range 64).foldl (fun b j => b.push ((List.range 16).foldl (fun m i => max m q[16 * j + i]!) 0).toUInt8) b
  q.foldl (fun b x => b.push x.toUInt8) b
/-- raises of the parts `K`; 1024 rows in a chunk -/
structure Rows where
  K : Array RK
  ix : Std.HashMap RK Nat
  d : Array (Thunk ByteArray)
namespace Rows
def mk' (K : Array RK) (len : Nat) (L : Array Nat) : Rows := ⟨K, (List.range K.size).foldl (fun m i => m.insert K[i]! i) (Std.HashMap.emptyWithCapacity K.size), thunks len L⟩
variable (R : Rows)
def raw : Raw := { Y := #[], oT := 0, w := 1, nb := 64, ix := #[], tv := #[], rz := R.d }
/-- raise of row `r` -/
def val (r t : Nat) : Nat := R.raw.bas r + R.raw.fac r * R.raw.bin r t
/-- raise of a part, `0` if it has no row -/
def rz (c c' a b t : Nat) : Nat := let r := R.ix.getD (c, c', a, b) R.K.size; if R.K[r]? = some (c, c', a, b) then R.val r t else 0
/-- the table `Q` with these raises instead of its own -/
def tab (Q : Tab) : Tab := { Q with rz := R.rz, mz := fun _ _ _ _ _ _ => 0 }
/-- the raises of `Q` are not smaller -/
def le (Q : Tab) : Bool :=
  let N := R.K.size
  let ts := (List.range (N / 64 + 1)).map fun i => Task.spawn fun _ => (List.range 64).all fun j => let r := 64 * i + j; match R.K[r]? with
    | none => true
    | some (c, c', a, b) => (List.range 1024).all fun t => Nat.ble (R.val r t) (Q.rz c c' a b t)
  ts.all Task.get
end Rows

/-! ## The check -/
/-- a rectangle without its table -/
def rct0 (Q : Tab) (k : Nat) (X Y : Side) : Rct :=
  { c := X.c, c' := Y.c, a := X.a, b := Y.a, zp := X.z, zq := Y.z, R := X.R Q.Y, u := X.u Q.Y, S := Y.R Q.Y, v := Y.u Q.Y
    X0 := 0, X1 := X.w Q.Y, Y0 := 0, Y1 := Y.w Q.Y, n := 2 ^ k, V00 := 0, V01 := 0, V10 := 0, V11 := 0 }
/-- everything about one rectangle -/
def oneS (Q : Tab) (Z : Setup) (o o' kd : Nat) (F : Num.Fmt) (XS YS : Array Side) (A : Array (List (SideC × XCell × Int × Int))) (B : Array (List (SideC × YCell))) (p : Nat × Nat) : Bool :=
  let r := rct Q o Z.ku kd Z.P.k XS[p.1]! YS[p.2]!
  (tabP F r.V00 && tabP F r.V01 && tabP F r.V10 && tabP F r.V11 && Q.dom o Z.ku kd r) &&
  ((!r.zq || (Nat.beq r.V00 r.V01 && Nat.beq r.V10 r.V11)) && (!r.zp || (Nat.beq r.V00 r.V10 && Nat.beq r.V01 r.V11))) &&
  match A[p.1]?, B[p.2]? with
  | some X, some Y => rectOK Z o' X Y r.V00 r.V01 r.V10 r.V11
  | _, _ => false
/-- `fileB` with given strings, one task for every rectangle -/
def fileS (Q : Tab) (Z : Setup) (E : Env) (o kd : Nat) (XS YS : List Side) (J : List (Nat × Nat)) (C : List (Nat × Nat)) (S : List Nat) (co : Bool) (A : StrX) (B : StrY) : Bool :=
  let w := payOf Z E XS YS; let F := mkFmtS (2 ^ Z.P.k) 64; let XA := XS.toArray; let YA := YS.toArray
  let l := J.map fun p => rct0 Q Z.P.k XA[p.1]! YA[p.2]!
  XS.all (sideChk Q.Y) && YS.all (sideChk Q.Y) && C.all (fun c => covB Q l c.1 c.2) && S.all (covZ Q l) && (!co || hasB l 0 0 0 0 true true) &&
  XS.all (fun s => !s.z || cOB w.kb Z.ku (2 ^ Z.P.k) w.c' s.b) && YS.all (fun s => !s.z || cOB w.kb Z.ku (2 ^ Z.P.k) w.c s.b) &&
  Nat.blt 0 E.ns && Nat.ble (kapS E (E.n1 / E.ns)) w.kb && envOK Z E &&
  match A, B with
  | some A, some B => let A := A.toArray; let B := B.toArray; (J.map fun p => Task.spawn fun _ => oneS Q Z o (o + w.c' + w.c) kd F XA YA A B p).all Task.get
  | _, _ => false

/-! ## The raises that are needed (nothing is proved) -/
/-- as `needs`, with given strings; the raise for `T / 2`, at least 0, `2^28 - 1` for a refused pair -/
def needsS (Q : Tab) (Z : Setup) (E : Env) (o kd : Nat) (XS YS : List Side) (J : List (Nat × Nat)) (A : StrX) (B : StrY) : List (Task (Array Nat)) :=
  let Q := { Q with rz := fun _ _ _ _ _ => 0 }
  let k := Z.P.k; let n : Nat := 2 ^ k; let w := payOf Z E XS YS; let o' := o + w.c' + w.c; let XA := XS.toArray; let YA := YS.toArray
  let A := (A.getD []).toArray; let B := (B.getD []).toArray
  let sc := fun (x : Int) => x * 65536 / (Z.U * Z.U) + 1
  let un := fun (x : Int) => ((x * 60000 * Z.ku * 65536 / (72057594037927936 * kd * n) + 2) / 2).toNat
  let bad : Array Nat := Array.replicate 1024 268435455
  J.map fun p => Task.spawn fun _ =>
    match A[p.1]?, B[p.2]? with
    | some X, some Y =>
      if X.any fun c => Y.any fun d => !Pr.rangeOK Z.P c.2.1 d.2 then bad else
      let r := rct Q o Z.ku kd k XA[p.1]! YA[p.2]!
      let z := X.foldl (fun (z : Array Int) c => Y.foldl (fun (z : Array Int) d =>
        let l0 := Pr.ip c.1.a r.V00 r.V10; let l1 := Pr.ip c.1.a r.V01 r.V11; let h0 := Pr.ip c.1.b r.V00 r.V10; let h1 := Pr.ip c.1.b r.V01 r.V11
        let T := Z.t c.2.1 d.2; let sp := fun t => Pr.spl 64 n t (Array.emptyWithCapacity n)
        let v := #[(sp (Pr.ip d.1.a l0 l1), sc c.2.2.1, T.1), (sp (Pr.ip d.1.b l0 l1), sc c.2.2.1, T.2.1), (sp (Pr.ip d.1.a h0 h1), sc c.2.2.2, T.2.2.1), (sp (Pr.ip d.1.b h0 h1), sc c.2.2.2, T.2.2.2)]
        let lo : Int := -1000000000000000000000000
        let ga := Pr.tab n fun i => v.foldl (fun z q => max z (sc (Pr.gi q.2.2 i) - (((q.1.getD i 0 : Nat) : Int) - o') / 65536)) lo
        let gb := Pr.tab n fun i => v.foldl (fun z q => max z (q.2.1 - (((q.1.getD i 0 : Nat) : Int) - o') / 65536)) lo
        let ch := Pr.tab n fun i => let i' := (i + 1) % n; decide (max (Pr.gi ga i) (Pr.gi ga i') ≤ max (Pr.gi gb i) (Pr.gi gb i'))
        let nd := Pr.tab n fun i => let w := fun (c : Bool) => if c then Pr.gi ga i else Pr.gi gb i; max (w (ch.getD i true)) (w (ch.getD ((i + n - 1) % n) true))
        Pr.tab n fun i => max (Pr.gi z i) (max (Pr.gi nd i) (Pr.gi nd ((i + 1) % n)))) z) (Pr.tab n fun _ => -1000000000000000000000000)
      let h := Pr.tab (n / 2) fun i => max (Pr.gi z i) (Pr.gi z (n - 1 - i))
      Pr.tab 1024 fun t => un (if n ≤ 2048 then Pr.gi h (t * n / 2048) else (List.range (n / 2048)).foldl (fun m e => max m (Pr.gi h (t * (n / 2048) + e))) (Pr.gi h (t * (n / 2048))))
    | _, _ => bad
/-- the parts of the rectangles in the order of their first occurrence, each with the largest of its raises (its rectangle, the strips, the corner) -/
def rowsOf (XS YS : List Side) (J : List (Nat × Nat)) (L : List (Task (Array Nat))) : Array (RK × Array Nat) := Id.run do
  let XA := XS.toArray; let YA := YS.toArray
  let mut m : Std.HashMap RK Nat := Std.HashMap.emptyWithCapacity J.length
  let mut z : Array (RK × Array Nat) := Array.emptyWithCapacity J.length
  for (p, t) in J.zip L do
    let X := XA[p.1]!; let Y := YA[p.2]!; let k : RK := (X.c, Y.c, X.a, Y.a); let v := t.get
    match m[k]? with
    | none => m := m.insert k z.size; z := z.push (k, v)
    | some i => z := z.modify i fun (k, u) => (k, Pr.tab 1024 fun t => max u[t]! v[t]!)
  return z
/-- keys (4 words of 2 bytes a row) and rows, written to two files; failure if a pair was refused -/
def writeRows (f : String) (l : Array (RK × Array Nat)) : IO Unit := do
  for (k, v) in l do if v.any (· ≥ 268435455) then throw (IO.userError s!"refused part {k}")
  IO.FS.writeBinFile (f ++ ".key") (l.foldl (fun b (k, _) => pushW 2 k.2.2.2.toUInt64 (pushW 2 k.2.2.1.toUInt64 (pushW 2 k.2.1.toUInt64 (pushW 2 k.1.toUInt64 b)))) ByteArray.empty)
  IO.FS.writeBinFile (f ++ ".row") (l.foldl (fun b (_, v) => encRow b v) (ByteArray.emptyWithCapacity (1092 * l.size)))
/-- the keys from the literal -/
def keysOf (n : Nat) (x : Nat) : Array RK := let b := bytesA 64 x (8 * n) (ByteArray.emptyWithCapacity (8 * n))
  let g := fun i => (b.get! (2 * i)).toNat + 256 * (b.get! (2 * i + 1)).toNat
  (Array.range n).map fun i => (g (4 * i), g (4 * i + 1), g (4 * i + 2), g (4 * i + 3))
end SigmaFifteen.Sto
