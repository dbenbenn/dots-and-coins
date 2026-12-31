import Solutions.Sigma15.StoR
import Solutions.Sigma15.TriQ
/-! # Certificate and runs of S from stored bytes: 64-bit words, two's complement (nothing is assumed of the data) -/
set_option autoImplicit false
namespace SigmaFifteen.Sto
open Tri Tri.K
def u64 (b : ByteArray) (i : Nat) : Nat := Nat.fold 8 (fun j _ z => z + (b.get! (8 * i + j)).toNat <<< (8 * j)) 0
def i64 (b : ByteArray) (i : Nat) : Int := let x := u64 b i; if x < 9223372036854775808 then x else (x : Int) - 18446744073709551616
def readRuns (b : ByteArray) : Nat → Nat → List Rn
  | 0, _ => []
  | k + 1, o => let n := u64 b (o + 2); ⟨u64 b o, u64 b (o + 1), (Array.range n).map fun i => i64 b (o + 3 + i)⟩ :: readRuns b k (o + 3 + n)
/-- the certificate, `l` the runs of S; header: modes, nodes, columns, merged nodes, `c0`; then nodes, merged nodes, constant row, modes -/
def certOf (b : ByteArray) (Y : Array Nat) (oT : Nat) (l : List Rn) : Inp :=
  let g := u64 b; let NM := g 0; let nN := g 1; let R := g 2; let m := g 3
  let X := (Array.range m).map fun i => g (5 + nN + i); let o := 5 + nN + m
  ⟨⟨(Array.range nN).map fun i => g (5 + i), NM, R, (Array.range NM).map fun q => (Array.range nN).map fun k => (Array.range R).map fun r => i64 b (o + R + (q * nN + k) * R + r),
      (Array.range R).map fun r => i64 b (o + r)⟩, X, Y, oT, mkV X l, i64 b 4⟩
/-- the data of the triangle check -/
def dat (Q : Tab) (I : Inp) : Dat := let lT := I.lT; mkDat I Q.tv (Q.raise I.X lT)
/-- diagnosis, not part of the proof: for the largest cell `i` the numbers of empty, quick, good and failing triples `k0 ≤ k`, and good and failing pieces `k < k0` -/
def diag (D : Dat) (k0 i : Nat) : Array Nat :=
  let ts := (List.range (i + 1)).map fun j => Task.spawn fun _ => (List.range (j + 1)).foldl (fun (c : Array Nat) k =>
    let up := fun (n : Nat) => c.modify n (· + 1)
    if D.X[j + 1]! + D.X[k + 1]! < D.X[i]! then up 0 else
    if k0 ≤ k then
      if D.quick i j k then up 1
      else if D.go 36 ⟨i, 0, 0⟩ ⟨j, 0, 0⟩ ⟨k, 0, 0⟩ (D.bnd ⟨i, 0, 0⟩ ⟨j, 0, 0⟩ ⟨k, 0, 0⟩) then up 2 else up 3
    else (List.range 16).foldl (fun c t => let b : Tb := ⟨⟨i, 0, 0⟩, ⟨j, 0, 0⟩, ⟨k, 0, 0⟩, 32 * t, 32 * t + 32⟩; if D.goT 40 b (D.tbd b) then c.modify 4 (· + 1) else c.modify 5 (· + 1)) c) #[0, 0, 0, 0, 0, 0]
  ts.foldl (fun a t => let c := t.get; (Array.range 6).map fun n => a[n]! + c[n]!) #[0, 0, 0, 0, 0, 0]
/-- the failing triples -/
def fails (D : Dat) (k0 i : Nat) : List (Nat × Nat × Nat) :=
  ((List.range (i + 1)).map fun j => Task.spawn fun _ => ((List.range (j + 1)).filter fun k => !(if k0 ≤ k then D.cell i j k else D.cellT i j k)).map fun k => (i, j, k)).flatMap Task.get
def diags (D : Dat) (k0 : Nat) (l : List Nat) : IO Unit := do
  let t0 ← IO.monoMsNow
  IO.println s!"merged nodes {D.m}, threshold {D.T}, {(← IO.monoMsNow) - t0} ms"
  for i in l do
    let t0 ← IO.monoMsNow
    let a ← IO.lazyPure fun _ => diag D k0 i
    IO.println s!"i {i} {a} {(← IO.monoMsNow) - t0} ms"
    if a[3]! + a[5]! > 0 then IO.println s!"FAIL {(fails D k0 i).map fun x => (x.1, x.2.1, x.2.2)}"
end SigmaFifteen.Sto
