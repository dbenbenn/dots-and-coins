/-!
# The circle sums by whole arcs: the integer checker

Raw `Nat` operations and explicit recursors (kernel speed).  A *run* is a stretch of the arc of angles `j * dA` (`dA = (π/6)/2^16`) that uses one
symmetry `x ↦ L x + o` (`L` one of 12 matrices of the table `GT`, `o` a lattice point) and one window of 1024 angle steps; its *pieces* are
consecutive sub-arcs, each inside one record of a block of the table.
-/
set_option autoImplicit false
namespace SigmaFourteen.PartH

local infixl:65 " +' " => Nat.add
local infixl:65 " -' " => Nat.sub
local infixl:70 " *' " => Nat.mul
local infixl:75 " >>' " => Nat.shiftRight
local infixl:75 " <<' " => Nat.shiftLeft
local notation "IF " c " THEN " a " ELSE " b => @Bool.rec (fun _ => Nat) b a c

noncomputable section

/-- a tree with a number in each leaf, read by the low bits of an index -/
inductive Tr : Type
  | lf (n : Nat) : Tr
  | nd (l r : Tr) : Tr

def trGet : Tr → Nat → Nat := @Tr.rec (fun _ => Nat → Nat) (fun n _ => n)
  (fun _ _ il ir id => IF Nat.beq (Nat.land id (nat_lit 1)) (nat_lit 0) THEN il (id >>' (nat_lit 1)) ELSE ir (id >>' (nat_lit 1)))

def and2 (a b : Bool) : Bool := @Bool.rec (fun _ => Bool) false b a

/-- `192 * 2^46`: the offset of the coordinates -/
def BY : Nat := nat_lit 13510798882111488
/-- `2^52` -/
def DB : Nat := nat_lit 4503599627370496
/-- `2^60` -/
def K60 : Nat := nat_lit 1152921504606846976
def M64 : Nat := nat_lit 18446744073709551615
def M128 : Nat := nat_lit 340282366920938463463374607431768211455
def M384 : Nat := nat_lit 39402006196394479212279040100143613805079739270465446667948293404245721771497210611414266254884915640806627990306815
def M96 : Nat := nat_lit 79228162514264337593543950335
def M20 : Nat := nat_lit 1048575
def M60 : Nat := nat_lit 1152921504606846975

/-- the state: the index of the end of the arc done, the sums `T`, `S` of the two kinds of terms, the number of pieces, the flag -/
structure St where
  a : Nat
  TP : Nat
  TN : Nat
  SP : Nat
  SN : Nat
  n : Nat
  ok : Bool

/-- `y = ((cf A + sf B) >> 60 + O) - (cf + sf)`, the coordinate (units `2^-46`, offset `BY`) of the end of a piece -/
def yk (A B O cf sf : Nat) : Nat := (((cf *' A +' sf *' B) >>' (nat_lit 60)) +' O) -' (cf +' sf)

def tst (lo Y hi : Nat) : Bool := and2 (Nat.ble lo Y) (Nat.ble Y hi)
def tst2 (lo1 hi1 lo2 hi2 Y1 Y2 : Nat) : Bool := and2 (tst lo1 Y1 hi1) (tst lo2 Y2 hi2)
def n0p (W0 tb1 tb2 D1 D2 : Nat) : Nat := W0 +' (nat_lit 256) *' (tb1 *' D1 +' tb2 *' D2) +' (DB <<' (nat_lit 28))
def n0n (tb1 tb2 D1 D2 : Nat) : Nat := (nat_lit 256) *' DB *' (tb1 +' tb2) +' ((D1 +' D2) <<' (nat_lit 27))
def epl (tb1 tb2 Y1a Y2a Y1b Y2b : Nat) : Nat := (nat_lit 3) *' tb1 *' Y2b +' (nat_lit 3) *' (Y2a <<' (nat_lit 19)) +' tb2 *' Y1a +' (Y1b <<' (nat_lit 19))
def emi (tb1 tb2 Y1a Y2a Y1b Y2b : Nat) : Nat := (nat_lit 3) *' tb1 *' Y2a +' (nat_lit 3) *' (Y2b <<' (nat_lit 19)) +' tb2 *' Y1b +' (Y1a <<' (nat_lit 19))

def pcD (sg : Bool) (dl : Nat) (s : St) (tests : Bool) (N0p N0n Ep Em : Nat) : St :=
  St.mk (s.a +' dl) (s.TP +' dl *' N0p) (s.TN +' dl *' N0n)
    (s.SP +' (IF sg THEN Em ELSE Ep)) (s.SN +' (IF sg THEN Ep ELSE Em)) (s.n +' (nat_lit 1)) (and2 s.ok tests)

def pcC (sg : Bool) (O1D O2D dl lb Y1a Y2a Y1b Y2b : Nat) (s : St) (k : Nat → Nat → Nat → St → St)
    (W0 tb1 tb2 lo1 hi1 lo2 hi2 : Nat) : St :=
  k lb Y1b Y2b
    (pcD sg dl s
      (and2 (tst2 lo1 hi1 lo2 hi2 Y1b Y2b) (and2 (tst2 lo1 hi1 lo2 hi2 Y1a Y2a) (and2 (Nat.ble dl (nat_lit 256)) (and2 (Nat.ble (nat_lit 1) dl) (Nat.ble lb (nat_lit 1024))))))
      (n0p W0 tb1 tb2 (O1D -' lo1) (O2D -' lo2))
      (n0n tb1 tb2 (O1D -' lo1) (O2D -' lo2))
      (epl tb1 tb2 Y1a Y2a Y1b Y2b)
      (emi tb1 tb2 Y1a Y2a Y1b Y2b))

def pcB (sg : Bool) (O1D O2D dl lb Y1a Y2a Y1b Y2b : Nat) (s : St) (k : Nat → Nat → Nat → St → St) (rc : Nat) : St :=
  pcC sg O1D O2D dl lb Y1a Y2a Y1b Y2b s k (Nat.land rc M96) (Nat.land (rc >>' (nat_lit 96)) M20) (Nat.land (rc >>' (nat_lit 116)) M20)
    (Nat.land (rc >>' (nat_lit 136)) M60) (Nat.land (rc >>' (nat_lit 196)) M60) (Nat.land (rc >>' (nat_lit 256)) M60) (rc >>' (nat_lit 316))

def ykf (A B O ent : Nat) : Nat := yk A B O (Nat.land ent M64) (ent >>' (nat_lit 64))

/-- the table entry `(cos, sin/√3)` of the local index `l` of a window `wt` -/
def tent (wt l : Nat) : Nat := Nat.land (wt >>' (l <<' (nat_lit 7))) M128
/-- the record `i` of a block -/
def trec (blk i : Nat) : Nat := Nat.land (blk >>' (i *' (nat_lit 384))) M384

def piece (A1 B1 A2 B2 O1 O2 O1D O2D : Nat) (sg : Bool) (blk wt : Nat) (ridx dl lo Y1a Y2a : Nat) (s : St)
    (k : Nat → Nat → Nat → St → St) : St :=
  pcB sg O1D O2D dl (lo +' dl) Y1a Y2a (ykf A1 B1 O1 (tent wt (lo +' dl))) (ykf A2 B2 O2 (tent wt (lo +' dl))) s k (trec blk ridx)

/-- the state after one piece -/
def pst (A1 B1 A2 B2 O1 O2 O1D O2D : Nat) (sg : Bool) (blk wt ridx dl lo Y1a Y2a : Nat) (s : St) : St :=
  piece A1 B1 A2 B2 O1 O2 O1D O2D sg blk wt ridx dl lo Y1a Y2a s (fun _ _ _ s' => s')

/-- one step of the loop over the pieces: the state is forced before the rest of the pieces are processed -/
def pieceK (fr : St → Bool) (A1 B1 A2 B2 O1 O2 O1D O2D : Nat) (sg : Bool) (blk wt : Nat) (ih : Nat → Nat → Nat → Nat → St → St)
    (hs lo Y1a Y2a : Nat) (s : St) : St :=
  (fun lb s' => @Bool.rec (fun _ => St) s' (ih (hs >>' (nat_lit 15)) lb (ykf A1 B1 O1 (tent wt lb)) (ykf A2 B2 O2 (tent wt lb)) s')
        (fr s'))
    (lo +' Nat.land (hs >>' (nat_lit 6)) (nat_lit 511))
    (pst A1 B1 A2 B2 O1 O2 O1D O2D sg blk wt (Nat.land hs (nat_lit 63)) (Nat.land (hs >>' (nat_lit 6)) (nat_lit 511)) lo Y1a Y2a s)

def pieces (fr : St → Bool) (A1 B1 A2 B2 O1 O2 O1D O2D : Nat) (sg : Bool) (blk wt : Nat) :
    Nat → Nat → Nat → Nat → Nat → St → St :=
  @Nat.rec (fun _ => Nat → Nat → Nat → Nat → St → St) (fun _ _ _ _ s => s)
    (fun _ ih => pieceK fr A1 B1 A2 B2 O1 O2 O1D O2D sg blk wt ih)

/-- the `k`-th nibble of a group entry -/
def nib (ge k : Nat) : Nat := Nat.land (Nat.shiftRight ge (Nat.mul 4 k)) (nat_lit 15)

/-- the coefficient of a coordinate: `R5 (lp - ln) + 2^60` -/
def coef (R5 lp ln : Nat) : Nat := Nat.sub (Nat.add (Nat.mul R5 lp) K60) (Nat.mul R5 ln)

/-- a run (its fields unpacked): the block `blk`, the group `g`, the window `h`, the lattice offsets `ib`, `jb`, the number of
pieces `np` and the pieces `hs` (6 + 9 bits each) -/
def runCore (fr : St → Bool) (R0 : Nat) (GT : Nat) (WT : Tr) (blk g h ib jb np hs : Nat) (s : St) : St :=
  (fun lo wt ge R5 =>
    (fun A1 B1 A2 B2 O1 O2 => (fun ent =>
      pieces fr A1 B1 A2 B2 O1 O2 (O1 +' DB) (O2 +' DB) (Nat.beq (ge >>' (nat_lit 32)) (nat_lit 1)) blk wt np hs lo
        (ykf A1 B1 O1 ent) (ykf A2 B2 O2 ent)
        (St.mk s.a s.TP s.TN s.SP s.SN s.n
          (and2 s.ok (and2 (Nat.ble g (nat_lit 11)) (and2 (Nat.ble ((nat_lit 1024) *' h) s.a)
            (and2 (Nat.ble lo (nat_lit 1024)) (Nat.ble (nat_lit 64) ((nat_lit 2) *' ib +' jb))))))))
      (tent wt lo))
      (coef R5 (nib ge (nat_lit 0)) (nib ge (nat_lit 4))) (coef R5 (nib ge (nat_lit 1)) (nib ge (nat_lit 5)))
      (coef R5 (nib ge (nat_lit 2)) (nib ge (nat_lit 6))) (coef R5 (nib ge (nat_lit 3)) (nib ge (nat_lit 7)))
      ((((nat_lit 2) *' ib +' jb)) <<' (nat_lit 46)) ((jb +' (nat_lit 128)) <<' (nat_lit 46)))
    (s.a -' (nat_lit 1024) *' h) (trGet WT h) (Nat.land (GT >>' ((nat_lit 36) *' g)) (nat_lit 68719476735)) (R0 <<' (nat_lit 5))

/-- a run: `r` holds block (13 bits), group (4), window (6), `ib`, `jb` (8 each), number of pieces (7), then the pieces -/
def runOne (fr : St → Bool) (R0 : Nat) (GT : Nat) (WT BT : Tr) (r : Nat) (s : St) : St :=
  runCore fr R0 GT WT (trGet BT (Nat.land r (nat_lit 8191))) (Nat.land (r >>' (nat_lit 13)) (nat_lit 15)) (Nat.land (r >>' (nat_lit 17)) (nat_lit 63))
    (Nat.land (r >>' (nat_lit 23)) (nat_lit 255)) (Nat.land (r >>' (nat_lit 31)) (nat_lit 255)) (Nat.land (r >>' (nat_lit 39)) (nat_lit 127)) (r >>' (nat_lit 46)) s

/-- the forcing of the state: every number of it is evaluated -/
def forceB (s : St) : Bool := Nat.ble (nat_lit 0) (s.TP +' s.TN +' s.SP +' s.SN)

def runs (fr : St → Bool) (R0 : Nat) (GT : Nat) (WT BT : Tr) : List Nat → St → St :=
  @List.rec Nat (fun _ => St → St) (fun s => s)
    (fun r _ ih s => (fun s' => @Bool.rec (fun _ => St) s' (ih s') (fr s')) (runOne fr R0 GT WT BT r s))

end
end SigmaFourteen.PartH
