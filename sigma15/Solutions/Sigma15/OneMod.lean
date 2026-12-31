import Solutions.Sigma15.OneLine
/-! # Boxes, cells, the affine model of the cosine (compiled, no Mathlib) -/
set_option autoImplicit false
namespace SigmaFifteen.One
/-- `y = (λ, λ w)` with `|λ - lam| ≤ el`, `|w - wv| ≤ ev`; `f ≥ (lam + el) ev`, `rho` radius, `mh ≥ |y|`, `m2 = |ŷ|^2` rounded down, `mu = lam (1 + 3 wv^2)` rounded down;
`W` weight `2^-50` rounded up, `dc`: distance of `ŷ` from the centroid -/
structure Node where
  W : Nat
  lam : Nat
  wv : Nat
  el : Nat
  f : Nat
  rho : Nat
  mh : Nat
  m2 : Nat
  mu : Nat
  dc : Nat
deriving Inhabited

/-- a cell of distances: `rc ± a`; `ir = 2^50 / rc`, `av ≥ 2^30 a / (rc - a)` -/
structure Cel where
  rc : Nat
  a : Nat
  ir : Nat
  av : Nat
deriving Inhabited
def mkCel (rc a : Nat) : Cel := ⟨rc, a, p50 / rc, 1073741824 * a / (rc - a) + 1⟩

/-- the squared distance of the lattice point `(L1 - 256, L2 - 256)`, `nl` its square, from `ŷ` -/
@[inline] def dist2 (n : Node) (L1 L2 nl : Nat) : Nat :=
  nl * p50 + n.m2 + 512 * (n.lam * 33554432) + 1536 * (n.lam * n.wv) - (2 * L1 * (n.lam * 33554432) + 6 * L2 * (n.lam * n.wv))
/-- no arc: `R - |y| ≥ r` or `R + |y| ≤ r` on the whole box -/
@[inline] def empt (C : Cel) (R rho mh : Nat) : Bool := C.rc + C.a + mh + rho ≤ R || R + 2 + rho + mh + C.a ≤ C.rc

/-- remainder of second order; `V` first order, `u ≥ 2^25/(R - rho)` -/
@[inline] def remQ (C : Cel) (X V u rho : Nat) : Nat :=
  let ru := rho * u / 33554432 + 1
  let t2 := C.av * ru / 33554432 + 1
  let t := (ru * ru / 2097152 + 1) * (1073741824 + 2 * C.av) / 1073741824 + 1
  (C.av * C.a / 33554432 + 1) * u / 67108864 + 1 + ((X + 1) * (t + t2) / 1073741824 + 1) + (V * (C.av + 32 * ru + 3 * t2) / 1073741824 + 1)

/-- the model of `x` on a box and a cell; `R = isq (dist2 ..)`, `N = dist2 ..` -/
@[inline] def model (C : Cel) (n : Node) (L1 L2 N R : Nat) : Mdl :=
  let X := (C.rc * C.rc + (N - n.m2)) * 1073741824 / (2 * C.rc * R)
  let eX := 3 + 2 * X / R
  let iR := p50 / R
  let A := X * iR / 1073741824
  let t2 := X * C.ir / 1073741824
  let exr := 8 + 3 * (eX * C.ir / 1073741824 + 1)
  let O := c256 + 768 * n.wv
  let c := L1 * 33554432 + 3 * L2 * n.wv
  let eg := 1024 + (eX * (C.ir + iR) / 4194304)
  let g1 := dist (A * c + C.ir * (2 * O - c)) (A * (n.mu + O) + C.ir * O) / 33554432 + eg
  let y2 := n.lam * n.wv / 33554432
  let g2 := dist (A * (L2 * 33554432) + C.ir * (c512 - L2 * 33554432)) (A * (y2 + c256) + C.ir * (c256)) / 33554432 + eg
  let sl := dist iR t2 * C.a / 1048576
  let V := sl + 1 + (exr * C.a / 1048576 + 1) + (((n.el * g1 + 3 * (n.f * g2)) / 32768 + 1) * (iR + 5) / 1073741824 + 1)
  let u := p50 / (R - n.rho) + 2
  let Q := remQ C (X + eX) V u n.rho + eX + (exr * C.a / 1048576 + 2)
  let gb := ((X + eX) / 32 + 1 + (R + 40000000) * (C.ir + 1) / 33554432 + 1) * (iR + 5) / 33554432 + 1
  ⟨X, V, Q, decide (iR < t2), sl, 2 * gb, R, iR⟩

/-! ### `M`: boxes of directions -/
/-- `ŷ = (U1, U2) 2^-50`, the direction of `(1, wv)`; `el`: half width in `w`; `ze`: distance from the tangent line, `2^-35` -/
structure MNode where
  W : Nat
  U1 : Nat
  U2 : Nat
  wv : Nat
  el : Nat
  ze : Nat
  rho : Nat
  dc : Nat
deriving Inhabited

@[inline] def distM (n : MNode) (L1 L2 nl : Nat) : Nat := (nl + 1) * p50 + 512 * n.U1 + 1536 * n.U2 - (2 * L1 * n.U1 + 6 * L2 * n.U2)
def modelM (C : Cel) (n : MNode) (L1 L2 N R : Nat) : Mdl :=
  let X := (C.rc * C.rc + N - p50) * 1073741824 / (2 * C.rc * R)
  let eX := 4 + 2 * X / R + 2048 / C.rc
  let iR := p50 / R
  let A := X * iR / 1073741824
  let t2 := X * C.ir / 1073741824
  let exr := 8 + 3 * (eX * C.ir / 1073741824 + 1)
  -- `l·(-3w, 1) = 3 (l2 - w l1)`
  let lt := 3 * dist (L2 * 33554432 + 256 * n.wv) (L1 * n.wv + c256)
  let g1 := (dist A C.ir + 64 + (eX * (C.ir + iR) / 536870912)) * (lt + 1) / 33554432 + 2 + eX / 134217728
  let gb := ((X + eX) / 32 + 1 + (R + 40000000) * (C.ir + 1) / 33554432 + 1) * (iR + 5) / 33554432 + 1
  let sl := dist iR t2 * C.a / 1048576
  let ez := gb * (n.ze + 1) / 1073741824 + 1
  let V := sl + 1 + (exr * C.a / 1048576 + 1) + ((n.el * g1 / 32768 + 1) * (iR + 5) / 1073741824 + 1) + ez
  let u := p50 / (R - n.rho) + 2
  let Q := remQ C (X + eX) V u n.rho + eX + (exr * C.a / 1048576 + 2) + ez
  ⟨X, V, Q, decide (iR < t2), sl, 2 * gb, R, iR⟩


end SigmaFifteen.One
