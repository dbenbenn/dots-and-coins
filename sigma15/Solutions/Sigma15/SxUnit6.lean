import Solutions.Sigma15.SxUnit2
/-!
# Up to 16384 tiles: the deposit of a tangent arc
Copy of `NumUnit6.lean` for the unit and the accumulators of `SxDef.lean`, made by `native/pairs/clone`.
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.NF
open SigmaFifteen.Num hiding sq
open MeasureTheory SigmaFourteen Finset Tile Ends Arcs Rule

theorem tanIn_loop (F : Fmt) (sg : Bool) (t : Tan) (r : Rts) (L0 L1 kk m i : ℕ) (A : Acc) : tanIn F sg t r L0 L1 kk m i A =
    Acc.loop F sg (fun x => cond (Nat.ble t.fc (F.T * x)) (tw0 t.P r (adist (F.T * x) t.fc)) (L0 - tw0 t.P r (adist (F.T * x) t.fc)))
      (fun x => cond (Nat.ble t.fc (F.T * x)) (tw1 t.P r (adist (F.T * x) t.fc)) (L1 - tw1 t.P r (adist (F.T * x) t.fc))) (fun _ => 0)
      (fun x => cond (Nat.ble t.fc (F.T * x)) t.df kk + tch t.P t.v t.e r (adist (F.T * x) t.fc)) m i A := by
  induction m generalizing i A with
  | zero => rfl
  | succ m ih =>
    rw [tanIn, Acc.loop, ih]
    simp only [add', mul', sub']
    cases Nat.ble t.fc (F.T * (i + 1)) <;> rfl

end SigmaFifteen.NF
