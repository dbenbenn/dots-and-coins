import Solutions.Sigma15.NumFinS
/-!
# The integer checker: the error of a mixture, lane by lane (kernel definitions)

If the true weights are `w (1 + δ)`, `|δ| ≤ η`, and both sums of weights are `1`, the digit of the mixture is wrong by at most `η` times the digit and at most `η` times one minus the digit.
So only the lanes in which something happens pay for the weights.
-/
set_option autoImplicit false
namespace SigmaFifteen.Num

/-- lanewise division by `2 ^ 16`, rounded up -/
def cel16 (F : Fmt) (x : ℕ) : ℕ := shr16 F (x +' 65535 *' F.J)
/-- The mixture from the sum `t` of the strings of the pieces with weights of sum `2 ^ 16`. A lane in which all pieces are exact stays exact: every other error, however small, costs a square root. -/
def S4.mixC (F : Fmt) (t : S4) : S4 :=
  (fun a b => ⟨a, b, cel16 F t.dl, cel16 F t.rs +' (cel16 F t.m0 -' a) +' (cel16 F t.m1 -' b)⟩) (shr16 F t.m0) (shr16 F t.m1)
def mixCS (tab : ℕ) (C : Cell) (F : Fmt) (L : List (Box × ℕ × RegH)) : S4 :=
  S4.mixC F (L.foldr (fun x t => S4.addw x.2.1 (region2 tab x.1 C F x.2.2) t) S4.zero)
/-- `s` with the errors of the weights: at most `e` units, and at most `et / 2 ^ 30` of the digit and of one minus the digit -/
def S4.sharp (F : Fmt) (e et : ℕ) (s : S4) : S4 :=
  ⟨s.m0, s.m1, s.dl, s.rs +' (fun sp => fmin F (e *' F.J) (cel16 F (cel16 F (4 *' et *' fmin F (fmax F s.m0 s.m1 +' sp) (fmax F (F.T *' F.J -' s.m0) (F.T *' F.J -' s.m1) +' sp)))))
    (s.dl +' rotD F s.dl +' s.rs)⟩
/-- The number `LN` stores the strings of `N` for the pieces `LL`. -/
def cellNs (tab : ℕ) (C : Cell) (F : Fmt) (AN e et : ℕ) (LL : List (Box × ℕ × RegH)) (LN : ℕ) : Bool :=
  piecesOK tab C F AN LL && (fun s => s4OK F s && (fun s => s4OK F s && stOK F s LN F.n 0) (s.sharp F e et)) (mixCS tab C F LL) && Nat.blt LN (1 <<' (64 *' F.n)) && Nat.ble e (1 <<' 46) && Nat.ble et (1 <<' 40)
/-- `LN`, `LD` store the strings of `N` and of `D = M - N`; `LM`: the boxes of the directions with their hints -/
def cellDNs (tab : ℕ) (C : Cell) (F : Fmt) (AN e et : ℕ) (LL LM : List (Box × ℕ × RegH)) (LN LD : ℕ) : Bool :=
  piecesOK tab C F AN LL && piecesOK tab C F AN LM &&
    (fun s m => s4OK F s && s4OK F m && (fun s m => s4OK F s && stOK F s LN F.n 0 && s4OK F m && (fun d => s4OK F d && stOK F d LD F.n 0) (S4.diff F m s)) (s.sharp F e et) (m.sharp F e et))
    (mixCS tab C F LL) (mixCS tab C F LM) && Nat.blt LN (1 <<' (64 *' F.n)) && Nat.blt LD (1 <<' (64 *' F.n)) && Nat.ble e (1 <<' 46) && Nat.ble et (1 <<' 40)
end SigmaFifteen.Num
