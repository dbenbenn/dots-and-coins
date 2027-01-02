import Solutions.Sigma15R.BesW
/-! # Pairs: the symmetry check of the waves of a node (program, no Mathlib)

`symOK l`: the list is mapped to itself (up to the order and entries 0) by the turn of the frequency by 60 degrees, `(a, b) ↦ ((a - b)/2, (3 a + b)/2)` with the same `m, C, D`,
and by the reflection `(a, b) ↦ (-a, b)` with `C, -D`; `a + b` is even; frequency 0 has only modes `m ≡ 0 mod 6` with `D = 0`.
Each comparison is one of sorted lists. Nothing about the order of the sort is used in the proof, only that it is a permutation. -/
set_option autoImplicit false
namespace SigmaFifteen.Bes

/-- the turned wave -/
def rotW (w : WD) : WD := ⟨(w.a - w.b) / 2, (3 * w.a + w.b) / 2, w.m, w.C, w.D⟩
/-- the reflected wave -/
def refW (w : WD) : WD := ⟨-w.a, w.b, w.m, w.C, -w.D⟩
/-- the key of the sort (nothing here is trusted) -/
def kW (w : WD) : Nat := ((w.a + 1024).toNat * 4096 + (w.b + 1024).toNat) * 256 + w.m
def srtW (l : List WD) : List WD := l.mergeSort fun v w => Nat.ble (kW v) (kW w)
def eqW : List WD → List WD → Bool
  | [], [] => true
  | v :: l, w :: r => if v = w then eqW l r else false
  | _, _ => false
/-- the entry is not 0 -/
def nzW (w : WD) : Bool := w.C != 0 || w.D != 0
/-- parity, and the condition at frequency 0 -/
def okW (w : WD) : Bool := (w.a + w.b) % 2 == 0 && (w.a != 0 || w.b != 0 || (w.m % 6 == 0 && w.D == 0))
/-- **the waves are symmetric** -/
def symOK (l : List WD) : Bool :=
  let n := l.filter nzW
  let s := srtW n
  n.all okW && eqW (srtW (n.map rotW)) s && eqW (srtW (n.map refW)) s
end SigmaFifteen.Bes
