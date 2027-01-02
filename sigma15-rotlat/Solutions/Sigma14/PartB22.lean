import Solutions.Sigma14.PartB3
/-! Part B22: the kernel checker of the tables (definitions).  Explained in `fourteen/tri/README.md`. -/
namespace SigmaFourteen.PartB
noncomputable section
local infixl:65 " +' " => Nat.add
local infixl:65 " -' " => Nat.sub
local infixl:70 " *' " => Nat.mul
local infixl:75 " <<' " => Nat.shiftLeft
local infixl:75 " >>' " => Nat.shiftRight
local infixl:60 " &' " => Nat.land

/-- `f p` for all `p < n` -/
def allB (n : Nat) (f : Nat → Bool) : Bool := @Nat.rec (fun _ => Bool) true (fun p ih => and' (f p) ih) n
/-- `∑ m < n, f m` -/
def sumB (n : Nat) (f : Nat → Nat) : Nat := @Nat.rec (fun _ => Nat) (nat_lit 0) (fun m ih => ih +' f m) n
/-- lane `i` of 128 bits -/
def lan (w i : Nat) : Nat := dig w ((nat_lit 128) *' i)
/-- lane `r` of 40 bits -/
def l40 (w r : Nat) : Nat := (w >>' ((nat_lit 40) *' r)) &' (nat_lit 1099511627775)

/-! rows of the factors: 33 modes of 144 lanes of 40 bits, entries biased by `2^12` -/
def m5760 : Nat := (nat_lit 1) <<' (nat_lit 5760) -' (nat_lit 1)
def rowm (A m : Nat) : Nat := (A >>' ((nat_lit 5760) *' m)) &' m5760
/-- inner product of a row and a reversed row -/
def dot (a b : Nat) : Nat := l40 (a *' b) (nat_lit 143)
/-- the 33 inner products, in lanes of 128 bits -/
def dots (A B : Nat) : Nat := sumB (nat_lit 33) (fun m => dot (rowm A m) (rowm B m) <<' ((nat_lit 128) *' m))
/-- reversal of `2^d` lanes -/
def rv (d : Nat) : Nat → Nat := @Nat.rec (fun _ => Nat → Nat) (fun w => w)
  (fun d ih w => (ih (w &' ((nat_lit 1) <<' ((nat_lit 40) <<' d) -' (nat_lit 1))) <<' ((nat_lit 40) <<' d)) +' ih (w >>' ((nat_lit 40) <<' d))) d
def rvok (a b : Nat) : Bool := Nat.beq (rv (nat_lit 8) a) (b <<' (nat_lit 4480))
/-- ones in `n` lanes of 40 bits -/
def on40 (n : Nat) : Nat := Nat.div ((nat_lit 1) <<' ((nat_lit 40) *' n) -' (nat_lit 1)) (nat_lit 1099511627775)
/-- one node: `A` the rows, `B` the reversed rows, `Q` the sums of the rows, `K KR` the constant row, `sk` its sum, `ln` the linear term -/
def nodeok (A B Q KR sk ln : Nat) : Bool :=
  and' (allB (nat_lit 4752) (fun r => Nat.blt (l40 A r) (nat_lit 8192)))
    (and' (allB (nat_lit 33) (fun m => rvok (rowm A m) (rowm B m)))
      (and' (Nat.beq (dots A (on40 (nat_lit 4752))) Q)
        (Nat.beq (dot (rowm A (nat_lit 0)) KR +' (nat_lit 10737418240)) (ln +' (nat_lit 16384) *' lan Q (nat_lit 0) +' (nat_lit 4096) *' sk))))
/-- the constant row -/
def kapok (K KR sk KC : Nat) : Bool :=
  and' (allB (nat_lit 144) (fun r => Nat.blt (l40 K r) (nat_lit 32768)))
    (and' (Nat.blt K ((nat_lit 1) <<' (nat_lit 5760))) (and' (rvok K KR) (and' (Nat.beq (dot K (on40 (nat_lit 144))) sk)
      (Nat.beq ((nat_lit 3) *' (dot K KR +' (nat_lit 38654705664))) (KC +' (nat_lit 98304) *' sk)))))

/-- ones in 33 lanes of 128 bits -/
def on33 : Nat := Nat.div ((nat_lit 1) <<' (nat_lit 4224) -' (nat_lit 1)) M128
/-- `∑ |M m| w m` -/
def wsum (W w : Nat) : Nat := sumB (nat_lit 33) (fun m => absd (lan W m) (nat_lit 16777216) *' lan w m)
/-- the word of a pair of nodes is the word of the Gram matrix -/
def wok (W A B Qi Qj : Nat) : Bool :=
  and' (Nat.beq (dots A B +' (nat_lit 2432696320) *' on33) ((W &' ((nat_lit 1) <<' (nat_lit 4224) -' (nat_lit 1))) +' (nat_lit 4096) *' (Qi +' Qj)))
    ((fun s => and' (Nat.ble s (nat_lit 603979776)) (Nat.beq (W >>' (nat_lit 4224) +' s) ((nat_lit 603979776) +' ((nat_lit 16777216) <<' (nat_lit 128)))))
      (sumB (nat_lit 33) (lan W)))
/-- the values at the grid points of a list -/
def capseg (W thr : Nat) (l : List Nat) : Bool := @List.rec Nat (fun _ => Bool) true (fun h _ ih => and' (Nat.ble (dig (W *' h) (nat_lit 4352)) thr) ih) l
def capsegs (W R pad : Nat) (l : List (List Nat)) : Nat → Bool := @List.rec (List Nat) (fun _ => Nat → Bool) (fun _ => true)
  (fun h _ ih q => and' (capseg W ((nat_lit 8388608) *' dg80 R ((nat_lit 80) *' q) +' (nat_lit 1284483674333344243384320) -' pad) h) (ih (q +' (nat_lit 1)))) l
def capmono (R : Nat) : Bool :=
  and' (allB (nat_lit 21) (fun q => Nat.ble (dg80 R ((nat_lit 80) *' q)) (nat_lit 2147483648)))
    (and' (allB (nat_lit 9) (fun q => Nat.ble (dg80 R ((nat_lit 80) *' (q +' (nat_lit 2)))) (dg80 R ((nat_lit 80) *' (q +' (nat_lit 1))))))
      (and' (allB (nat_lit 9) (fun q => Nat.ble (dg80 R ((nat_lit 80) *' (q +' (nat_lit 12)))) (dg80 R ((nat_lit 80) *' (q +' (nat_lit 11))))))
        (and' (Nat.ble (dg80 R (nat_lit 80)) (dg80 R (nat_lit 0))) (Nat.ble (dg80 R (nat_lit 880)) (dg80 R (nat_lit 0))))))
/-- one pair of nodes; `G` holds the two weighted sums, `PD WG` the weights -/
def pairok (W A B Qi Qj R G PD WG WL : Nat) (sg : List (List Nat)) : Bool :=
  and' (wok W A B Qi Qj) (and' (Nat.ble (wsum W on33) (nat_lit 67108864)) (and' (Nat.ble (wsum W WG) (lan G (nat_lit 0))) (and' (Nat.ble (wsum W WL) (lan G (nat_lit 1)))
    (and' (capmono R) (and' (Nat.ble (wsum W PD) (nat_lit 1180591620717411303424)) (capsegs W R (wsum W PD) sg (nat_lit 1)))))))
/-- the bounds of the fourth derivatives of a cell -/
def mbok (r g0 g1 g2 g3 : Nat) : Bool :=
  (fun a b => and' (and' (Nat.ble (lan g0 (nat_lit 0)) a) (and' (Nat.ble (lan g1 (nat_lit 0)) a) (and' (Nat.ble (lan g2 (nat_lit 0)) a) (Nat.ble (lan g3 (nat_lit 0)) a))))
    (and' (Nat.ble (lan g0 (nat_lit 1)) b) (and' (Nat.ble (lan g1 (nat_lit 1)) b) (and' (Nat.ble (lan g2 (nat_lit 1)) b) (Nat.ble (lan g3 (nat_lit 1)) b)))))
    (dg80 r (nat_lit 1680)) (r >>' (nat_lit 1760) &' (nat_lit 0xffffffffffffffffffff))

/-! the trigonometric rows -/
/-- `u - 2^50` is `2^23 (P - N) / S` up to `4` -/
def acc1 (S P N u : Nat) : Bool :=
  and' (Nat.ble u (nat_lit 2251799813685248)) (and'
    (Nat.ble ((nat_lit 8388608) *' P +' (nat_lit 1125899906842624) *' S) ((u +' (nat_lit 4)) *' S +' (nat_lit 8388608) *' N))
    (Nat.ble (u *' S +' (nat_lit 8388608) *' N) ((nat_lit 8388608) *' P +' (nat_lit 1125899906842628) *' S)))
/-- next value of the recurrence -/
def nx (cb a b f p q u v : Nat) : Nat := cb *' (nat_lit 2) *' a +' (nat_lit 2147483648) *' b +' (nat_lit 2147483648) *' (f *' p) +' (nat_lit 1152921504606846976) *' u
def tloop (TV cb : Nat) (n : Nat) : (m a0 b0 a1 b1 a2 b2 a3 b3 c0 d0 c1 d1 c2 d2 c3 d3 : Nat) → Bool :=
  @Nat.rec (fun _ => (m a0 b0 a1 b1 a2 b2 a3 b3 c0 d0 c1 d1 c2 d2 c3 d3 : Nat) → Bool) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => true)
    (fun _ ih m a0 b0 a1 b1 a2 b2 a3 b3 c0 d0 c1 d1 c2 d2 c3 d3 =>
      and' ((fun S => and' (acc1 S a0 b0 (lan TV ((nat_lit 34) -' m))) (and' (acc1 S a1 b1 (lan TV ((nat_lit 69) -' m)))
        (and' (acc1 S a2 b2 (lan TV ((nat_lit 104) -' m))) (acc1 S a3 b3 (lan TV ((nat_lit 139) -' m)))))) ((nat_lit 1) <<' ((nat_lit 30) *' m)))
      (ih (m +' (nat_lit 1)) c0 d0 c1 d1 c2 d2 c3 d3
        (nx cb c0 d0 (nat_lit 0) (nat_lit 0) (nat_lit 0) b0 a0) (nx cb d0 c0 (nat_lit 0) (nat_lit 0) (nat_lit 0) a0 b0)
        (nx cb c1 d1 (nat_lit 1) c0 d0 b1 a1) (nx cb d1 c1 (nat_lit 1) d0 c0 a1 b1)
        (nx cb c2 d2 (nat_lit 2) c1 d1 b2 a2) (nx cb d2 c2 (nat_lit 2) d1 c1 a2 b2)
        (nx cb c3 d3 (nat_lit 3) c2 d2 b3 a3) (nx cb d3 c3 (nat_lit 3) d2 c2 a3 b3))) n
def sumok (TV f : Nat) : Bool :=
  and' (Nat.beq (lan TV ((nat_lit 35) *' f +' (nat_lit 1))) (nat_lit 1125899906842624))
    (and' (Nat.ble (lan TV ((nat_lit 35) *' f)) (nat_lit 40532396646334464))
      (Nat.beq (lan TV ((nat_lit 35) *' f) +' sumB (nat_lit 33) (fun m => lan TV ((nat_lit 35) *' f +' (nat_lit 34) -' m))) (nat_lit 73183493944770560)))
/-- `4!`-derivative bounds; `p / 2^12` bounds the sine from below -/
def loc1 (σ p m : Nat) : Bool :=
  or' (Nat.ble (m *' m *' ((m *' m -' (nat_lit 1)) *' ((m *' m -' (nat_lit 4)) *' (m *' m -' (nat_lit 9))))) ((nat_lit 105) *' (σ *' (m *' m *' (m *' m)))))
    (Nat.ble ((nat_lit 281474976710656) *' ((m *' m *' m) *' (p *' p *' p)) +' (nat_lit 6917529027641081856) *' ((m *' m) *' (p *' p))
        +' (nat_lit 70835497243044678205440) *' (m *' p) +' (nat_lit 290142196707511001929482240)) (σ *' (m *' m *' m) *' (p *' p *' p *' (p *' p *' p) *' p)))
def trow (TV p : Nat) : Bool :=
  (fun cb sg => (fun a => and' (Nat.ble cb (nat_lit 2147483648)) (and'
    (tloop TV cb (nat_lit 33) (nat_lit 0) (nat_lit 1) (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 0)
      cb (nat_lit 1073741824) (nat_lit 1073741824) (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 0))
    (and' (allB (nat_lit 4) (sumok TV)) (and' (Nat.ble a (nat_lit 1073741824))
      (and' (Nat.ble ((nat_lit 68719476736) *' (p *' p) +' a *' a) (nat_lit 1152921504606846976))
        (allB (nat_lit 33) (loc1 (sg &' (nat_lit 0xffffffffffffffff)) p))))))) (absd cb (nat_lit 1073741824) +' (sg >>' (nat_lit 64) &' (nat_lit 0xffffffff))))
    (TV >>' (nat_lit 17920) &' M128) (TV >>' (nat_lit 18048))
/-- interpolation between two rows: `PD` bounds the error -/
def cellok (PD c c1 p : Nat) : Bool :=
  (fun d => and' (Nat.ble c1 c) (and' (Nat.ble ((nat_lit 68719476736) *' (p *' p) +' absd c (nat_lit 1073741824) *' absd c (nat_lit 1073741824)) (nat_lit 1152921504606846976))
    (and' (Nat.ble ((nat_lit 68719476736) *' (p *' p) +' absd c1 (nat_lit 1073741824) *' absd c1 (nat_lit 1073741824)) (nat_lit 1152921504606846976))
    (allB (nat_lit 33) (fun m => (fun w => or'
      (Nat.ble ((nat_lit 8388608) *' (m *' m *' (m *' m -' (nat_lit 1)) *' d) +' (nat_lit 110680464442257309696)) ((nat_lit 27670116110564327424) *' w))
      (and' (Nat.blt (nat_lit 0) p) (Nat.ble ((nat_lit 140737488355328) *' ((m *' (nat_lit 4096) +' m *' m *' p) *' d) +' (nat_lit 36893488147419103232) *' (p *' p *' p))
        ((nat_lit 9223372036854775808) *' (p *' p *' p) *' w)))) (lan PD m)))))) ((c -' c1) *' (c -' c1))
def cbF (TG : TabF) (g : Nat) : Nat := TG g >>' (nat_lit 17920) &' M128
/-- the list `l` holds the first blocks of the rows from `g` on -/
def lchk (TG : TabF) (l : List Nat) : Nat → Nat → Bool := @List.rec Nat (fun _ => Nat → Nat → Bool) (fun g e => Nat.beq g (e +' (nat_lit 1)))
  (fun h _ ih g e => and' (Nat.beq h (TG g &' m4480)) (ih (g +' (nat_lit 1)) e)) l
def lchks (TG : TabF) (ga : Nat) (l : List (List Nat)) : Nat → Bool := @List.rec (List Nat) (fun _ => Nat → Bool) (fun q => Nat.beq q (nat_lit 20))
  (fun h _ ih q => and' (lchk TG h (lan ga q) (lan ga (q +' (nat_lit 32)))) (ih (q +' (nat_lit 1)))) l
/-- the segments: `lan ga q` the first and `lan ga (q + 32)` the last grid point of the cap `q + 1` -/
def segok (TG : TabF) (ga : Nat) : Bool :=
  and' (allB (nat_lit 9) (fun q => and' (Nat.beq (lan ga q) (lan ga (q +' (nat_lit 33)))) (Nat.ble (cbF TG (lan ga (q +' (nat_lit 33))) +' ((nat_lit 1073741824) >>' (q +' (nat_lit 1)))) (nat_lit 2147483648))))
  (and' (allB (nat_lit 9) (fun q => and' (Nat.beq (lan ga (q +' (nat_lit 42))) (lan ga (q +' (nat_lit 11)))) (Nat.ble ((nat_lit 1073741824) >>' (q +' (nat_lit 1))) (cbF TG (lan ga (q +' (nat_lit 11)))))))
  (and' (and' (Nat.beq (lan ga (nat_lit 9)) (nat_lit 0)) (Nat.beq (cbF TG (nat_lit 0)) (nat_lit 2147483648)))
  (and' (and' (Nat.beq (lan ga (nat_lit 51)) (nat_lit 512)) (Nat.beq (cbF TG (nat_lit 512)) (nat_lit 0)))
  (and' (and' (Nat.beq (lan ga (nat_lit 32)) (lan ga (nat_lit 10))) (Nat.beq (cbF TG (lan ga (nat_lit 10))) (nat_lit 1073741824)))
    (allB (nat_lit 20) (fun q => and' (Nat.ble (lan ga q) (lan ga (q +' (nat_lit 32)))) (Nat.ble (lan ga (q +' (nat_lit 32))) (nat_lit 512))))))))

/-! the side tables -/
def dl72 (w i : Nat) : Nat := (w >>' ((nat_lit 72) *' i)) &' (nat_lit 4722366482869645213695)
/-- the layers: `E` thresholds, `Al Be` slopes and `PA PB` values at the thresholds, `lam` the weights (13 per layer), scaled by `2^16 720720 / 2` -/
def layok (K E Al Be PA PB lam : Nat) : Bool :=
  and' (Nat.beq (lan PA (nat_lit 0)) (nat_lit 0)) (and' (Nat.beq (lan PB (nat_lit 0)) (nat_lit 0)) (allB K (fun k =>
    and' (Nat.blt (lan E k) (lan E (k +' (nat_lit 1)))) (and' (Nat.beq (sumB (nat_lit 13) (fun t => lan lam ((nat_lit 13) *' k +' t))) (nat_lit 65536))
    (and' (Nat.beq (sumB (nat_lit 13) (fun t => lan lam ((nat_lit 13) *' k +' t) *' Nat.div (nat_lit 720720) (t +' (nat_lit 2)))) (lan Al k))
    (and' (Nat.beq (sumB (nat_lit 13) (fun t => lan lam ((nat_lit 13) *' k +' t) *' Nat.div (nat_lit 720720) ((t +' (nat_lit 1)) *' (t +' (nat_lit 2))))) (lan Be k))
    (and' (Nat.beq (lan PA (k +' (nat_lit 1))) (lan PA k +' lan Al k *' (lan E (k +' (nat_lit 1)) -' lan E k)))
      (Nat.beq (lan PB (k +' (nat_lit 1))) (lan PB k +' lan Be k *' (lan E (k +' (nat_lit 1)) -' lan E k))))))))))
/-- the bound of an `S` lane at the offset `a` of the interval of length `D` -/
def sok (D l00 l01 l11 n0 n1 G An sl a c : Nat) : Bool :=
  Nat.ble (((nat_lit 35184372088832) +' (nat_lit 53248) *' G +' (nat_lit 654311424)) *' (D *' D) *' (nat_lit 23616552960) +' (nat_lit 614030376960) *' (D *' (c *' n0 +' a *' n1)))
    ((sl +' (nat_lit 228698418577408) +' (nat_lit 27917287424)) *' (D *' D) *' (nat_lit 23616552960) +' (nat_lit 53248) *' (An *' (D *' D))
      +' (nat_lit 307015188480) *' (c *' c *' l00 +' (nat_lit 2) *' (a *' c) *' l01 +' a *' a *' l11))
/-- one piece: cell `c`, layer `k` -/
def pcok (XC GC EC : TabF) (NC K E Al Be PA PB m D S B P l00 l01 l11 n0 n1 p c k : Nat) : Bool :=
  (fun a0 a1 e => and' (Nat.blt a0 a1) (and' (Nat.ble a1 D) (and' (Nat.blt c NC) (and' (Nat.blt k K) (and' (Nat.ble (XC c) (m +' a0)) (and' (Nat.ble (m +' a1) (XC (c +' (nat_lit 1))))
    (and' (Nat.ble (lan E k) e) (and' (Nat.ble e (lan E (k +' (nat_lit 1)))) (and' (Nat.beq (dl72 (P <<' (nat_lit 72)) ((nat_lit 2) *' p)) a0)
    ((fun A Bn => and' (sok D l00 l01 l11 n0 n1 (GC c) A (dl72 S ((nat_lit 2) *' p)) a0 (D -' a0)) (and' (sok D l00 l01 l11 n0 n1 (GC c) A (dl72 S ((nat_lit 2) *' p +' (nat_lit 1))) a1 (D -' a1))
      (and' (Nat.ble Bn (dl72 B ((nat_lit 2) *' p) *' (nat_lit 23616552960))) (and' (Nat.ble Bn (dl72 B ((nat_lit 2) *' p +' (nat_lit 1)) *' (nat_lit 23616552960)))
      (and' (Nat.blt (dl72 S ((nat_lit 2) *' p)) (nat_lit 1152921504606846976)) (and' (Nat.blt (dl72 S ((nat_lit 2) *' p +' (nat_lit 1))) (nat_lit 1152921504606846976))
      (and' (Nat.blt (dl72 B ((nat_lit 2) *' p)) (nat_lit 288230376151711744)) (Nat.blt (dl72 B ((nat_lit 2) *' p +' (nat_lit 1))) (nat_lit 288230376151711744)))))))))
      (lan PA k +' lan Al k *' (e -' lan E k)) ((nat_lit 319488) *' (lan PB k +' lan Be k *' (e -' lan E k)))))))))))))
    (dl72 P ((nat_lit 2) *' p)) (dl72 P ((nat_lit 2) *' p +' (nat_lit 1))) (EC c)
/-- one node interval; `H` holds the cell and `2^32` times the layer of every piece -/
def sideok (XC GC EC : TabF) (NC K E Al Be PA PB m D S B P H l00 l01 l11 n0 n1 n : Nat) : Bool :=
  and' (Nat.blt (nat_lit 0) n) (and' (Nat.blt n (nat_lit 8192)) (and' (Nat.ble D (nat_lit 1482910)) (and' (Nat.beq (dl72 P ((nat_lit 2) *' n -' (nat_lit 1))) D)
    (and' (Nat.beq (S >>' ((nat_lit 144) *' n)) (nat_lit 0)) (and' (Nat.beq (B >>' ((nat_lit 144) *' n)) (nat_lit 0)) (and' (Nat.beq (P >>' ((nat_lit 144) *' n)) (nat_lit 0))
      (allB n (fun p => pcok XC GC EC NC K E Al Be PA PB m D S B P l00 l01 l11 n0 n1 p (lan H p &' (nat_lit 4294967295)) (lan H p >>' (nat_lit 32))))))))))
end
end SigmaFourteen.PartB
