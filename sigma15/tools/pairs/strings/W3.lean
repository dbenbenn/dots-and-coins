import Solutions.Sigma15.Ex.QRule
import Solutions.Sigma15.SxF3
import Solutions.Sigma15.Ex.NS
set_option autoImplicit false
open SigmaFifteen SigmaFifteen.Num SigmaFifteen.Sx SigmaFifteen.Pr
/- how often are cells at small distances refused, and why? cells of the state g3 of the tables -/

namespace XX
def halfs (n T w : Nat) (sg : Bool) : Nat → Nat → Array Nat → Array Nat
  | 0, _, A => A
  | f + 1, i, A => halfs n T w sg f (i + 1) (first n w sg i (T / 2) (T / 2) (T - T / 2) A)
def wrap (a b : Rc) : Bool :=
  let t (ua ub : Nat) : Bool := a.sl + ua + Sx.TU ≤ b.eh + ub || b.sl + ub + Sx.TU ≤ a.eh + ua
  if a.kind = 0 || b.kind = 0 then false else
  let ca := a.sl + a.eh; let cb := b.sl + b.eh
  if cb + Sx.TU < ca then t 0 Sx.TU else if ca + Sx.TU < cb then t Sx.TU 0 else t 0 0
def wraps (cd : Cd) (R : Array Rc) (thr : Nat) : Bool :=
  (R.any fun r => r.kind = 3 && thr ≤ r.eh - r.el + (r.sh - r.sl)) ||
  (R.any (fun r => Sx.TU / 2 ≤ r.eh - r.sl) && (List.range R.size).any fun k => (List.range 3).any fun q =>
    let kb := ((cd.ds[k]?).map (nbr · q)).getD R.size; decide (kb < R.size) && wrap R[k]! R[kb]!)
def regP (thr : Nat) (K : Ctx) (M sg : Bool) (c : IO.Ref Nat) (P : Pb) (A : Array Nat) : IO (Array Nat × Bool) := do
  let some B := Bx.of (if M then P.bM else P.b) | return (A, false)
  let R := recs K.tab K.tb K.cd (Bd.of B K.C) (Sx.TU / 64)
  if thr > 0 && wraps K.cd R thr then
    if P.w > 0 then c.modify (· + 1)
    return (halfs K.n K.T P.w sg K.n 0 A, true)
  return reg K.tab K.tb K.cd (Bd.of B K.C) K.n K.T P.w sg (Sx.TU / 64) A
def cell (thr : Nat) (n : Nat) (B : List (Bb × Bool)) (C : Num.Cell) (tb : Tb) : IO (Option (Array Fs) × Nat) := do
  let some cd := Cd.of C | return (none, 0)
  let T := Sx.TU / n; let K : Ctx := ⟨tabV, tb, C, cd, n, T⟩; let mut o := #[]; let c ← IO.mkRef 0
  for (b, d) in B do
    let mut A := Array.replicate (12 * n + 2) 0
    for P in b.P do let (A', ok) ← regP thr K false true c P A; if ok then A := A' else return (none, 1)
    let (F, ok) := fin n T true b.ew b.et A; if !ok then return (none, 2)
    if d then
      for P in b.P do let (A', ok) ← regP thr K true false c P A; if ok then A := A' else return (none, 3)
      let (G, ok) := fin n T false b.ew b.et A; if !ok then return (none, 4)
      o := (o.push F).push G
    else o := o.push F
  return (some o, ← c.get)
end XX
def rd (r : Nat) : Float := (r.toFloat / 268435456.0 * 100000.0).round / 100000.0
def rat (Z : Setup) (x : Int) : Float := Float.ofInt x / ((2 ^ Z.P.k : Nat) * (Z.U * Z.U : Nat) : Nat).toFloat
def mean (Z : Setup) (T : Array Int) : Float := rat Z (T.foldl (· + ·) 0) / T.size.toFloat
def go (k K : Nat) (cs : List (Nat × Nat)) : IO Unit := do
  let g := H8_1_2_2.g; let B := toB (H8_1_2_2.Bs.map (·, true)); let tb := Tb.of tabV
  let (Z, R) := mkSetup k 2048 1474405423 (g.L * g.ns) g.A g.ns g.V0 g.V1 NS.Kn (keysB B) true
  let E : Env := ⟨tabV, g.L * g.ns, g.A, g.ns, g.V1, NS.Kn, K, B, B, R, R⟩
  let some (X, c0, c1) := cellX Z E tb ⟨mkCell 2501818450 536872, none⟩ | return
  for (rc, rho) in cs do
    let mut s := s!"{rd rc} ({rd (2 * rho)}):"
    for thr in [0, 100 * Sx.TU, Sx.TU, Sx.TU / 2, Sx.TU / 4, Sx.TU / 16, Sx.TU / 64, Sx.TU / 256] do
      let (F, w) ← XX.cell thr (K * 2 ^ k) B (mkCell rc rho) tb
      match F with
      | none => s := s ++ s!" none{w}"
      | some F => match cellF (2 ^ k) K 2048 (keysB B) F R with
        | none => s := s ++ " bound?"
        | some S => let T := (Z.t X (Z.y S)); s := s ++ s!" {(mean Z T.1 * 100).round / 100}/{w}"
    IO.println s
  IO.println s!"caps {rat Z c0} {rat Z c1}"
def cells : List (List (Nat × Nat)) := [
  [(80531, 26845), (241592, 26845), (617402, 26845), (724776, 26845), (778463, 26845), (832150, 26845), (1744830, 26845), (2603824, 26845), (2764885, 26845), (2818572, 26845), (3265965, 44741), (3355443, 44741), (3981793, 44741), (6993450, 70642), (7276014, 70642), (9006716, 105963), (9642484, 105963), (10066330, 105963), (10278252, 105963), (11125943, 105963), (11337866, 105963), (11549789, 105963), (14524276, 143806), (16297867, 191741), (19749180, 191741), (20899618, 191741), (22206933, 244034), (24159191, 244034), (27772745, 309735), (32728477, 309735), (36909875, 402655), (53878831, 575220), (55029268, 575220), (59726889, 671090), (79188460, 805308), (83438688, 223698), (85675650, 223698), (87017827, 223698), (88807397, 223698), (89702182, 223698), (92023030, 251660), (95042929, 251660), (99069460, 251660), (101200167, 268437), (102273909, 268437), (102810780, 268437), (103884521, 268437), (104421392, 268437), (110537886, 287611), (114564418, 287611), (118214845, 309735), (118834311, 309735), (123170577, 309735), (129184563, 335546), (130526740, 335546), (136860140, 377489), (145164861, 377489), (149921202, 402655), (153142428, 402655), (153947734, 402655)],
  [(147640, 13423), (335544, 13423), (818728, 13423), (952946, 13423), (1194538, 13423), (1543504, 13423), (2385789, 13697), (2988399, 13697), (3838056, 22847), (5474670, 35322), (5827875, 35322), (5969157, 35322), (6181080, 35322), (8106044, 52982), (8741813, 52982), (11072963, 52982), (11602769, 52982), (13048946, 74567), (17398594, 99422), (26460066, 127828), (39124468, 201328), (42748346, 201328), (48737812, 251660), (49744445, 251660), (51865565, 287611), (54166440, 287611), (59391345, 335546), (66102231, 335546), (66773320, 335546), (74063783, 366050), (74795879, 366050), (82007032, 402655), (82812338, 402655), (85860998, 115045), (88852136, 115045), (93910467, 125831), (96427049, 125831), (99195290, 125831), (99459965, 138847), (100570732, 138847), (101959191, 138847), (105569185, 138847), (106124569, 138847), (107235336, 138847), (108418098, 149132), (109014621, 149132), (110505929, 149132), (111102453, 149132), (116876798, 161063), (119775900, 161063), (121708636, 161063), (123983626, 167774), (127003525, 167774), (129687880, 167774), (130023424, 167774), (133714412, 167774), (135161446, 188745), (141201244, 188745), (143466168, 188745), (156564980, 201328)],
  [(46976, 6712), (395942, 6712), (463051, 6712), (650956, 6712), (771752, 6712), (892548, 6712), (1913287, 6849), (1940679, 6849), (2296767, 6849), (2529593, 6849), (3008942, 6849), (3036334, 6849), (3159595, 6849), (5264799, 11547), (5780310, 17897), (5851893, 17897), (6496138, 17897), (6782469, 17897), (7068800, 17897), (7319340, 17897), (9261023, 26845), (11515881, 26845), (14396751, 37988), (15004529, 37988), (15232446, 37988), (15764252, 37988), (17777518, 50650), (18587889, 50650), (20309928, 50650), (22433535, 63915), (23583972, 63915), (28404854, 82176), (31856167, 82176), (34999854, 103246), (40162074, 103246), (40575052, 103246), (41194518, 103246), (46347059, 125831), (63921193, 167774), (84090324, 58357), (85724279, 58357), (93505017, 63915), (94016323, 63915), (94911108, 63915), (99001553, 63915), (105360916, 69424), (109387448, 74567), (114756157, 74567), (118245818, 80532), (118890063, 80532), (122272350, 80532), (122433411, 80532), (134128250, 89480), (140163154, 94373), (142428078, 94373), (145070490, 94373), (149470777, 102371), (150084993, 102371), (154589249, 102371), (160024137, 109816)]]

def pick (l : List (Nat × Nat)) : List (Nat × Nat) := (List.range l.length).filterMap fun i => if i % 4 = 0 then l[i]? else none
#eval go 9 4 (pick (cells.getD 0 []))
#eval go 9 4 (pick (cells.getD 2 []))
