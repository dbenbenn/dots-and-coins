/-! # Waves of part C, grouped by shell and mode: the program (integers only, nothing imported) -/
set_option autoImplicit false
namespace SigmaFifteen.Bes

/-- a wave: frequency `(a, b)`, mode `m`, coefficients of cosine and sine, unit `2^-30` -/
structure WD where
  a : Int
  b : Int
  m : Nat
  C : Int
  D : Int
deriving Inhabited, DecidableEq
def WD.N (w : WD) : Nat := (3 * w.a ^ 2 + w.b ^ 2).toNat
/-- the place of a shell in the list `Ns`, by a table (nothing here is trusted) -/
def posT (Ns : List Nat) : Array Nat := (Ns.foldl (fun (t : Array Nat × Nat) N => (t.1.set! N t.2, t.2 + 1)) (Array.replicate (Ns.foldl max 0 + 1) 0, 0)).1
/-- the wave belongs to a shell of the list and a mode below `M`, or has frequency 0 and vanishes in the mean (mode at least 1, or coefficient 0) -/
def wok (Na ps : Array Nat) (M : Nat) (w : WD) : Bool :=
  let N := w.N
  if N = 0 then 1 ≤ w.m || w.C == 0 else let s := ps.getD N 0; s < Na.size && Na.getD s 0 == N && w.m < M
/-- the sums of the cosine coefficients for each shell and mode -/
def grp (ps : Array Nat) (M : Nat) : List WD → Array Int → Array Int
  | [], G => G
  | w :: l, G => let N := w.N; grp ps M l (if N = 0 then G else G.modify (ps.getD N 0 * M + w.m) (· + w.C))
def dif (G A : Array Int) : Nat → Nat
  | 0 => 0
  | n + 1 => dif G A n + (G[n]! - 64 * A[n]!).natAbs
/-- **the waves `l` with the constant `P0` (unit `2^-30`) are bounded by the coefficients `A` with the constant `p` (unit `2^-24`)** -/
def wdOK (NM : Nat) (Ns : List Nat) (P0 : Int) (l : List WD) (p : Int) (A : Array Int) : Bool :=
  let Na := Ns.toArray; let ps := posT Ns; let M := NM + 1; let n := Ns.length * M
  NM ≤ 60 && Ns.all (fun N => 4 ≤ N) && l.all (wok Na ps M) &&
  83 * Int.ofNat (dif (grp ps M l (Array.replicate n 0)) A n) ≤ 1000 * (64 * p - P0)
end SigmaFifteen.Bes
