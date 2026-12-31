import Solutions.Sigma15.NumU
/-! # A tangent arc, for the unit of `SxPReg.lean` -/
set_option autoImplicit false
namespace SigmaFifteen.Sx
open SigmaFifteen.Num
def STEP : Nat := 2248839616
/-! Large numbers inside a function are read from their digits at every call; as constants (`noinline`) they are read once. The compiler takes the functions with `F`. -/
@[noinline] def T44 : Nat := 17592186044416
@[noinline] def T37 : Nat := 137438953472
@[noinline] def T60 : Nat := 1152921504606846976
def entryF (tab a : Nat) : Nat := (tab >>' (60 *' (a %' NA))) %' T60
@[csimp] theorem entry_eqF : @Num.entry = @entryF := rfl
def tanT (z eg gm lc dl w : Nat) (fc df : Nat) (ok : Bool) : Tan :=
  (fun x y vz s6 cm W2 => (fun P0 v C2 => (fun P => (fun m => ⟨ok && Nat.ble cm (1 <<' 37), fc, df, cond (Nat.blt (lane z 10) c0) m (m +' 2 *' v), cond (Nat.blt (lane z 10) c0) (m +' 2 *' v) m,
          (13 *' c0 *' lc) /' (6 <<' 100) +' v, P, v,
          (((absSum z -' adist (lane z 0) c0 -' nmax x y -' vz) *' lc) >>' 100) +' (eg *' (lc +' dl)) <<' 12 +' (gm *' dl) <<' 12 +' W2 +' C2 +' (P -' P0) +' cm <<' 11 +' 8⟩)
        ((s6 *' lc) /' (6 <<' 100) +' W2 +' C2)) (nmax P0 (nmax (v /' 2) (1 <<' 44))))
      (((nmax x y) *' lc) >>' 100) ((vz *' lc) >>' 100) ((cm *' cm) /' 22 +' 1))
    (adist (lane z 7) c0) (adist (lane z 8) c0) (adist (lane z 10) c0) (26 *' c0 -' (6 *' lane z 0 +' 2 *' lane z 14 +' 2 *' lane z 16 +' 3 *' lane z 20))
    ((gm *' (lc +' dl)) >>' 28 +' (w *' w) >>' 39 +' 2) ((w *' w *' 65) >>' 7 +' 1)
def tanA (b : Box) (C : Cell) (a z zU zV : Nat) : Tan :=
  (fun ek => (fun uc ur vc vr => (fun Rlo Rh eg => (fun w gm => (fun Rhi => (fun l1 l0 => (fun dl =>
        tanT z eg gm (l0 +' dl) dl w (cond (Nat.blt (rngC zV) (5 *' c0)) (a *' STEP +' (vc <<' 40) /' Rlo) (a *' STEP -' (vc <<' 40) /' Rlo))
          ((vr <<' 40) /' Rlo +' (vc <<' 40) /' Rlo -' (vc <<' 40) /' Rhi +' (w *' w *' w) /' (5 <<' 80) +' 160)
          (Nat.blt (rngC zU +' 2 *' ur <<' 28) (5 *' c0) && Nat.blt (1 <<' 27) Rlo && Nat.ble w (1 <<' 37) && Nat.ble gm (1 <<' 28) && Nat.ble ((vc <<' 40) /' Rlo) (a *' STEP)))
        ((l1 -' l0) /' 2 +' 1)) ((1 <<' 96) /' (C.rl *' Rlo) +' 1) ((1 <<' 96) /' (C.rp *' Rhi)))
      (Rh +' ((Rh *' w) >>' 40 *' w) >>' 40 +' 2)) (((vc +' vr) <<' 40) /' Rlo +' 1) (absG z +' eg))
    (uc -' ur) (uc +' ur) (errG b C 0 (absG z))) ((adist (rngC zU) (5 *' c0)) >>' 29 +' 1) (rngR zU >>' 29 +' ek) ((adist (rngC zV) (5 *' c0)) >>' 29) (rngR zV >>' 29 +' ek))
  (b.eY +' C.k0 +' 4)
def tanTF (z eg gm lc dl w : Nat) (fc df : Nat) (ok : Bool) : Tan :=
  (fun x y vz s6 cm W2 => (fun P0 v C2 => (fun P => (fun m => ⟨ok && Nat.ble cm T37, fc, df, cond (Nat.blt (lane z 10) c0) m (m +' 2 *' v), cond (Nat.blt (lane z 10) c0) (m +' 2 *' v) m,
          (13 *' c0 *' lc) /' (6 <<' 100) +' v, P, v,
          (((absSum z -' adist (lane z 0) c0 -' nmax x y -' vz) *' lc) >>' 100) +' (eg *' (lc +' dl)) <<' 12 +' (gm *' dl) <<' 12 +' W2 +' C2 +' (P -' P0) +' cm <<' 11 +' 8⟩)
        ((s6 *' lc) /' (6 <<' 100) +' W2 +' C2)) (nmax P0 (nmax (v /' 2) T44)))
      (((nmax x y) *' lc) >>' 100) ((vz *' lc) >>' 100) ((cm *' cm) /' 22 +' 1))
    (adist (lane z 7) c0) (adist (lane z 8) c0) (adist (lane z 10) c0) (26 *' c0 -' (6 *' lane z 0 +' 2 *' lane z 14 +' 2 *' lane z 16 +' 3 *' lane z 20))
    ((gm *' (lc +' dl)) >>' 28 +' (w *' w) >>' 39 +' 2) ((w *' w *' 65) >>' 7 +' 1)
@[csimp] theorem tanT_eqF : @tanT = @tanTF := rfl
def tanAF (b : Box) (C : Cell) (a z zU zV : Nat) : Tan :=
  (fun ek => (fun uc ur vc vr => (fun Rlo Rh eg => (fun w gm => (fun Rhi => (fun l1 l0 => (fun dl =>
        tanT z eg gm (l0 +' dl) dl w (cond (Nat.blt (rngC zV) (5 *' c0)) (a *' STEP +' (vc <<' 40) /' Rlo) (a *' STEP -' (vc <<' 40) /' Rlo))
          ((vr <<' 40) /' Rlo +' (vc <<' 40) /' Rlo -' (vc <<' 40) /' Rhi +' (w *' w *' w) /' (5 <<' 80) +' 160)
          (Nat.blt (rngC zU +' 2 *' ur <<' 28) (5 *' c0) && Nat.blt (1 <<' 27) Rlo && Nat.ble w T37 && Nat.ble gm (1 <<' 28) && Nat.ble ((vc <<' 40) /' Rlo) (a *' STEP)))
        ((l1 -' l0) /' 2 +' 1)) ((1 <<' 96) /' (C.rl *' Rlo) +' 1) ((1 <<' 96) /' (C.rp *' Rhi)))
      (Rh +' ((Rh *' w) >>' 40 *' w) >>' 40 +' 2)) (((vc +' vr) <<' 40) /' Rlo +' 1) (absG z +' eg))
    (uc -' ur) (uc +' ur) (errG b C 0 (absG z))) ((adist (rngC zU) (5 *' c0)) >>' 29 +' 1) (rngR zU >>' 29 +' ek) ((adist (rngC zV) (5 *' c0)) >>' 29) (rngR zV >>' 29 +' ek))
  (b.eY +' C.k0 +' 4)
@[csimp] theorem tanA_eqF : @tanA = @tanAF := rfl
def tan (tab : Nat) (b : Box) (C : Cell) (idx a : Nat) : Tan :=
  (fun e => (fun X J c s => tanA b C a (bias (gP0 b C X J (ptN idx) c s)) (bias (gU b X J c s)) (bias (gV b X J c s))) (ptX idx) (ptJ idx) (cosR e) (sinR e)) (entry tab a)
end SigmaFifteen.Sx
