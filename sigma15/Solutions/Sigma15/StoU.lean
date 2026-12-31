import Solutions.Sigma15.StoN
/-!
# Files of pairs, products once: the program

For every rectangle: products of all pairs of cells, the raise they need, its bytes, and the check against the table with exactly the raise that these bytes mean (`runU`). The result is a constant
of a compiled module. The nodal values are a slice of the table (`Slice`), `0` outside, so they are not above those of the table.
-/
set_option autoImplicit false
namespace SigmaFifteen.Sto
open Sx Num
open Pr (Setup XCell YCell)
/-- nodal values: for the node `k0 + i` the row `r[i] = (l0, n, f)` has `1025` values for each of the nodes `l0 ≤ l < l0 + n`, from place `f` on; a value is 4 letters, `48 +` six bits, lowest first.
The letters are one string: such a constant compiles in linear time -/
structure Slice where
  k0 : Nat
  r : Array (Nat × Nat × Nat)
  d : ByteArray
namespace Slice
variable (S : Slice)
@[inline] def six (i : Nat) : Nat := (S.d.get! i).toNat - 48
@[inline] def at' (i : Nat) : Nat := S.six (4 * i) + 64 * S.six (4 * i + 1) + 4096 * S.six (4 * i + 2) + 262144 * S.six (4 * i + 3)
def tv (k l t : Nat) : Nat := if Nat.ble S.k0 k && Nat.ble t 1024 then
  match S.r[k - S.k0]? with
  | none => 0
  | some (l0, n, f) => if Nat.ble l0 l && Nat.blt l (l0 + n) then S.at' (f + (l - l0) * 1025 + t) else 0
  else 0
/-- the values are not above those of `Q` -/
def le (Q : Tab) : Bool := ((List.range S.r.size).map fun i => Task.spawn fun _ => match S.r[i]? with
  | none => true
  | some (l0, n, _) => (List.range n).all fun j => (List.range 1025).all fun t => Nat.ble (S.tv (S.k0 + i) (l0 + j) t) (Q.tv (S.k0 + i) (l0 + j) t)).all Task.get
def tab (Q : Tab) : Tab := { Q with tv := S.tv, rz := fun _ _ _ _ _ => 0, mz := fun _ _ _ _ _ _ => 0 }
end Slice
/-- the raise that the bytes of one row mean -/
def rowV (b : ByteArray) (t : Nat) : Nat := let g := fun i => (b.get! i).toNat; (g 0 + 256 * g 1) * 16 + (g 2 + 256 * g 3) * min (g (68 + t)) (g (4 + t / 16))
/-- the table with one row of raises for all parts -/
def withRow (Q : Tab) (b : ByteArray) : Tab := { Q with rz := fun _ _ _ _ t => rowV b t }
abbrev PT := List ((SideC × XCell × Int × Int) × List ((SideC × YCell) × Pr.Tabs))
/-- the products -/
def prods (Z : Setup) (X : List (SideC × XCell × Int × Int)) (Y : List (SideC × YCell)) : PT := X.map fun c => (c, Y.map fun d => (d, Z.t c.2.1 d.2))
/-- `rectOK` with given products -/
def rectT (Z : Setup) (o : Nat) (P : PT) (V00 V01 V10 V11 : Nat) : Bool :=
  P.all fun c => c.2.all fun d => Pr.rangeOK Z.P c.1.2.1 d.1.2 &&
    let l0 := Pr.ip c.1.1.a V00 V10; let l1 := Pr.ip c.1.1.a V01 V11; let h0 := Pr.ip c.1.1.b V00 V10; let h1 := Pr.ip c.1.1.b V01 V11
    leC (2 ^ Z.P.k) Z.U o d.2 c.1.2.2.1 c.1.2.2.2 (Pr.ip d.1.1.a l0 l1) (Pr.ip d.1.1.b l0 l1) (Pr.ip d.1.1.a h0 h1) (Pr.ip d.1.1.b h0 h1)
theorem rectT_eq (Z : Setup) (o : Nat) (X : List (SideC × XCell × Int × Int)) (Y : List (SideC × YCell)) (V00 V01 V10 V11 : Nat) :
    rectT Z o (prods Z X Y) V00 V01 V10 V11 = rectOK Z o X Y V00 V01 V10 V11 := by
  unfold rectT prods rectOK
  rw [List.all_map]
  congr 1
  funext c
  simp only [Function.comp, List.all_map]
  rfl
/-- the raise for `T / 2` that these products need over the table `r` (without raise); nothing is proved of it -/
def needT (Z : Setup) (o' kd : Nat) (r : Rct) (P : PT) : Array Nat :=
  let k := Z.P.k; let n : Nat := 2 ^ k
  let sc := fun (x : Int) => x * 65536 / (Z.U * Z.U) + 1
  let un := fun (x : Int) => ((x * 60000 * Z.ku * 65536 / (72057594037927936 * kd * n) + 2) / 2).toNat
  let z := P.foldl (fun (z : Array Int) c => c.2.foldl (fun (z : Array Int) d =>
    let l0 := Pr.ip c.1.1.a r.V00 r.V10; let l1 := Pr.ip c.1.1.a r.V01 r.V11; let h0 := Pr.ip c.1.1.b r.V00 r.V10; let h1 := Pr.ip c.1.1.b r.V01 r.V11
    let T := d.2; let sp := fun t => Pr.spl 64 n t (Array.emptyWithCapacity n)
    let v := #[(sp (Pr.ip d.1.1.a l0 l1), sc c.1.2.2.1, T.1), (sp (Pr.ip d.1.1.b l0 l1), sc c.1.2.2.1, T.2.1), (sp (Pr.ip d.1.1.a h0 h1), sc c.1.2.2.2, T.2.2.1), (sp (Pr.ip d.1.1.b h0 h1), sc c.1.2.2.2, T.2.2.2)]
    let lo : Int := -1000000000000000000000000
    let ga := Pr.tab n fun i => v.foldl (fun z q => max z (sc (Pr.gi q.2.2 i) - (((q.1.getD i 0 : Nat) : Int) - o') / 65536)) lo
    let gb := Pr.tab n fun i => v.foldl (fun z q => max z (q.2.1 - (((q.1.getD i 0 : Nat) : Int) - o') / 65536)) lo
    let ch := Pr.tab n fun i => let i' := (i + 1) % n; decide (max (Pr.gi ga i) (Pr.gi ga i') ≤ max (Pr.gi gb i) (Pr.gi gb i'))
    let nd := Pr.tab n fun i => let w := fun (c : Bool) => if c then Pr.gi ga i else Pr.gi gb i; max (w (ch.getD i true)) (w (ch.getD ((i + n - 1) % n) true))
    Pr.tab n fun i => max (Pr.gi z i) (max (Pr.gi nd i) (Pr.gi nd ((i + 1) % n)))) z) (Pr.tab n fun _ => -1000000000000000000000000)
  let h := Pr.tab (n / 2) fun i => max (Pr.gi z i) (Pr.gi z (n - 1 - i))
  Pr.tab 1024 fun t => un (if n ≤ 2048 then Pr.gi h (t * n / 2048) else (List.range (n / 2048)).foldl (fun m e => max m (Pr.gi h (t * (n / 2048) + e))) (Pr.gi h (t * (n / 2048))))
/-- everything about one rectangle with a given table and given products -/
def oneT (Q : Tab) (Z : Setup) (o o' kd : Nat) (F : Num.Fmt) (X Y : Side) (P : PT) : Bool :=
  let r := rct Q o Z.ku kd Z.P.k X Y
  (tabP F r.V00 && tabP F r.V01 && tabP F r.V10 && tabP F r.V11 && Q.dom o Z.ku kd r) &&
  ((!r.zq || (Nat.beq r.V00 r.V01 && Nat.beq r.V10 r.V11)) && (!r.zp || (Nat.beq r.V00 r.V10 && Nat.beq r.V01 r.V11))) && rectT Z o' P r.V00 r.V01 r.V10 r.V11
/-- **one rectangle**: the bytes of its raise, and whether the check against them succeeds -/
def rowU (Q : Tab) (Z : Setup) (o o' kd : Nat) (F : Num.Fmt) (XS YS : Array Side) (A : Array (List (SideC × XCell × Int × Int))) (B : Array (List (SideC × YCell))) (p : Nat × Nat) : ByteArray × Bool :=
  match A[p.1]?, B[p.2]? with
  | some X, some Y =>
    if X.any fun c => Y.any fun d => !Pr.rangeOK Z.P c.2.1 d.2 then (ByteArray.empty, false) else
    let P := prods Z X Y
    let b := encRow (ByteArray.emptyWithCapacity 1092) (needT Z o' kd (rct Q o Z.ku kd Z.P.k XS[p.1]! YS[p.2]!) P)
    (b, oneT (withRow Q b) Z o o' kd F XS[p.1]! YS[p.2]! P)
  | _, _ => (ByteArray.empty, false)
/-- all rectangles, one task for each -/
def runU (Q : Tab) (Z : Setup) (E : Env) (o kd : Nat) (XS YS : List Side) (J : List (Nat × Nat)) (A : StrX) (B : StrY) : List (ByteArray × Bool) :=
  let w := payOf Z E XS YS; let F := mkFmtS (2 ^ Z.P.k) 64; let XA := XS.toArray; let YA := YS.toArray; let A := (A.getD []).toArray; let B := (B.getD []).toArray
  (J.map fun p => Task.spawn fun _ => rowU Q Z o (o + w.c' + w.c) kd F XA YA A B p).map Task.get
/-- what does not depend on the rectangles' tables -/
def glob (Q : Tab) (Z : Setup) (E : Env) (XS YS : List Side) (J : List (Nat × Nat)) (C : List (Nat × Nat)) (S : List Nat) (co : Bool) : Bool :=
  let w := payOf Z E XS YS; let XA := XS.toArray; let YA := YS.toArray; let l := J.map fun p => rct0 Q Z.P.k XA[p.1]! YA[p.2]!
  XS.all (sideChk Q.Y) && YS.all (sideChk Q.Y) && C.all (fun c => covB Q l c.1 c.2) && S.all (covZ Q l) && (!co || hasB l 0 0 0 0 true true) &&
  XS.all (fun s => !s.z || cOB w.kb Z.ku (2 ^ Z.P.k) w.c' s.b) && YS.all (fun s => !s.z || cOB w.kb Z.ku (2 ^ Z.P.k) w.c s.b) &&
  Nat.blt 0 E.ns && Nat.ble (kapS E (E.n1 / E.ns)) w.kb && envOK Z E
/-- the part of rectangle `p` -/
def keyU (XA YA : Array Side) (p : Nat × Nat) : RK := let X := XA[p.1]!; let Y := YA[p.2]!; (X.c, Y.c, X.a, Y.a)
/-- keys and rows, one for every rectangle in the order of `J`, written to two files; failure if a check failed -/
def writeU (f : String) (XS YS : List Side) (J : List (Nat × Nat)) (U : List (ByteArray × Bool)) : IO Unit := do
  let XA := XS.toArray; let YA := YS.toArray
  let bad := (J.zip U).filter fun x => !x.2.2
  if !bad.isEmpty then throw (IO.userError s!"refused: {bad.length} of {J.length} rectangles, parts {(bad.take 20).map fun x => keyU XA YA x.1}")
  IO.FS.writeBinFile (f ++ ".key") (J.foldl (fun b p => let k := keyU XA YA p; pushW 2 k.2.2.2.toUInt64 (pushW 2 k.2.2.1.toUInt64 (pushW 2 k.2.1.toUInt64 (pushW 2 k.1.toUInt64 b)))) ByteArray.empty)
  IO.FS.writeBinFile (f ++ ".row") (U.foldl (fun b x => b ++ x.1) (ByteArray.emptyWithCapacity (1092 * J.length)))
/-- the stored rows (1024 in a chunk): row `i` is not below the computed one -/
def leLit (d : Array (Thunk ByteArray)) (U : List (ByteArray × Bool)) : Bool :=
  let R : Rows := ⟨#[], Std.HashMap.emptyWithCapacity 0, d⟩; let U := U.toArray
  ((List.range (U.size / 64 + 1)).map fun i => Task.spawn fun _ => (List.range 64).all fun j => match U[64 * i + j]? with
    | none => true
    | some u => (List.range 1024).all fun t => Nat.ble (rowV u.1 t) (R.val (64 * i + j) t)).all Task.get
/-- the stored rows are not above the raises of `Q` -/
def leQ (d : Array (Thunk ByteArray)) (Q : Tab) (XS YS : List Side) (J : List (Nat × Nat)) : Bool :=
  let R : Rows := ⟨#[], Std.HashMap.emptyWithCapacity 0, d⟩; let XA := XS.toArray; let YA := YS.toArray; let J := J.toArray
  ((List.range (J.size / 64 + 1)).map fun i => Task.spawn fun _ => (List.range 64).all fun j => match J[64 * i + j]? with
    | none => true
    | some p => let k := keyU XA YA p; (List.range 1024).all fun t => Nat.ble (R.val (64 * i + j) t) (Q.rz k.1 k.2.1 k.2.2.1 k.2.2.2 t)).all Task.get
end SigmaFifteen.Sto
