import Lean
import Solutions.Sigma15.StoP
/-!
# The stored pair table: format

Bytes, read from a file into numbers (`nat_file%`), decoded chunk by chunk when they are needed. The numbers of the pairs are `k (k + 1) / 2 + l`, `l ≤ k`.
Nothing is assumed of the data: the raise is the minimum of the value of the bin and of its block of 16 bins, so the maxima over ranges are correct for any bytes.
-/
set_option autoImplicit false
namespace SigmaFifteen.Sto
section
open Lean Elab Term
/-- the `n` bytes at `lo` as a number, least byte first -/
def natOfBytes (b : ByteArray) (lo n : Nat) : Nat := go 64 lo n where
  go : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | f + 1, lo, n => if n ≤ 8 then (List.range n).foldr (fun i a => a * 256 + (b.get! (lo + i)).toNat) 0 else
    let h := n / 2; go f lo h + (go f (lo + h) (n - h) <<< (8 * h))
/-- `nat_files% "path" off len k`: `k` numbers of `len` bytes each from `off` on, as an array; the last one may be shorter -/
elab "nat_files% " p:str o:num n:num k:num : term => do
  let h ← IO.FS.Handle.mk p.getString .read
  let mut s := o.getNat
  while s > 0 do let c ← h.read (min s 1048576).toUSize; if c.size = 0 then throwError "end" else s := s - c.size
  let mut out : List Expr := []
  for _ in [0:k.getNat] do
    let mut b := ByteArray.empty
    let mut go := true
    while go && b.size < n.getNat do let c ← h.read (n.getNat - b.size).toUSize; if c.size = 0 then go := false else b := b ++ c
    out := mkRawNatLit (natOfBytes b 0 b.size) :: out
  let nat := Lean.mkConst ``Nat
  Lean.Meta.mkArrayLit nat out.reverse
end
/-- the `n` lowest bytes of a word, appended -/
def pushW : Nat → UInt64 → ByteArray → ByteArray
  | 0, _, a => a
  | n + 1, w, a => pushW n (w >>> 8) (a.push w.toUInt8)
/-- the same for a short number, word by word -/
def pushL : Nat → Nat → Nat → Nat → ByteArray → ByteArray
  | 0, _, _, _, a => a
  | f + 1, x, i, n, a => if n ≤ 8 then pushW n (x >>> i).toUInt64 a else pushL f x (i + 64) (n - 8) (pushW 8 (x >>> i).toUInt64 a)
/-- the `n` bytes of a number, appended to `a` -/
def bytesA : Nat → Nat → Nat → ByteArray → ByteArray
  | 0, _, _, a => a
  | f + 1, x, n, a => if n ≤ 128 then pushL 16 x 0 n a else
    let h := (n / 8 + 1) / 2 * 8; bytesA f (x >>> (8 * h)) (n - h) (bytesA f (x &&& ((1 <<< (8 * h)) - 1)) h a)
def thunks (len : Nat) (L : Array Nat) : Array (Thunk ByteArray) := L.map fun x => Thunk.mk fun _ => bytesA 64 x len (ByteArray.emptyWithCapacity len)

/-- the stored table -/
structure Raw where
  Y : Array Nat
  oT : Nat
  /-- bins of `[0, π]` are `w` angle steps, `16 nb` bins -/
  w : Nat
  nb : Nat
  /-- for every pair of cells: number of parts (1 byte), number of the first row (3 bytes) -/
  ix : Array (Thunk ByteArray)
  /-- `1025` values of 3 bytes for every pair of nodes, 256 pairs in a chunk -/
  tv : Array (Thunk ByteArray)
  /-- rows: base (2 bytes, unit `2^-12`), factor (2 bytes), `nb` maxima of blocks, `16 nb` values; 1024 rows in a chunk -/
  rz : Array (Thunk ByteArray)
@[inline] def rd (A : Array (Thunk ByteArray)) (c i : Nat) : Nat := match A[c]? with
  | some x => (x.get.get! i).toNat
  | none => 0
namespace Raw
variable (R : Raw)
@[inline] def num (k l : Nat) : Nat := k * (k + 1) / 2 + l
def tvv (k l t : Nat) : Nat := let i := num k l; let c := i / 256; let j := (i % 256 * 1025 + t) * 3
  rd R.tv c j + 256 * rd R.tv c (j + 1) + 65536 * rd R.tv c (j + 2)
def sp (c c' : Nat) : Nat := max 1 (rd R.ix 0 (num c c' * 4))
def row (c c' a b : Nat) : Nat := let j := num c c' * 4
  rd R.ix 0 (j + 1) + 256 * rd R.ix 0 (j + 2) + 65536 * rd R.ix 0 (j + 3) + (if c = c' then num a b else a * R.sp c c' + b)
/-- begin of a row, base, factor -/
def pos (r : Nat) : Nat := r % 1024 * (4 + 17 * R.nb)
def bas (r : Nat) : Nat := (rd R.rz (r / 1024) (R.pos r) + 256 * rd R.rz (r / 1024) (R.pos r + 1)) * 16
def fac (r : Nat) : Nat := rd R.rz (r / 1024) (R.pos r + 2) + 256 * rd R.rz (r / 1024) (R.pos r + 3)
def blk (r j : Nat) : Nat := rd R.rz (r / 1024) (R.pos r + 4 + j)
def bin (r j : Nat) : Nat := min (rd R.rz (r / 1024) (R.pos r + 4 + R.nb + j)) (R.blk r (j / 16))
/-- the largest value of the bins `i ≤ j < e` -/
def mxb (r e : Nat) : Nat → Nat → Nat → Nat
  | 0, _, z => z
  | f + 1, i, z => if e ≤ i then z else if i % 16 = 0 ∧ i + 16 ≤ e then mxb r e f (i + 16) (max z (R.blk r (i / 16))) else mxb r e f (i + 1) (max z (R.bin r i))
def tab : Tab where
  Y := R.Y
  oT := R.oT
  tv := R.tvv
  sp := R.sp
  rz c c' a b t := let r := R.row c c' a b; R.bas r + R.fac r * R.bin r (t / R.w)
  mz c c' a b t0 t1 := let r := R.row c c' a b; let e := (t1 - 1) / R.w + 1; R.bas r + R.fac r * R.mxb r e (e - t0 / R.w) (t0 / R.w) 0
end Raw
end SigmaFifteen.Sto
