import Solutions.Sigma15R.OneSumP
import Solutions.Sigma15R.OneSumR0
import Solutions.Sigma15R.OneSumR1
import Solutions.Sigma15R.OneSumR2
import Solutions.Sigma15R.OneSumR3
import Solutions.Sigma15R.OneSumR4
import Solutions.Sigma15R.OneSumR5
import Solutions.Sigma15R.OneSumR6
import Solutions.Sigma15R.OneSumR7
import Solutions.Sigma15R.OneSumR8
/-! # One far partner: the series above `s3` and `nb` -/
set_option autoImplicit false
namespace SigmaFifteen.FarR.OneB.Sm
open SigmaFourteen SigmaFifteen
theorem dS : ((DS : ℕ) : ℝ) = 156 * 2 ^ 54 := by unfold DS; norm_num
theorem dB : ((DB : ℕ) : ℝ) = 12 * 2 ^ 58 := by unfold DB; norm_num
/-- **the polynomial is above `FS` on the triangle** -/
theorem S_le (hb : BoxOK FS (156 * 2 ^ 54) cvS) (hc : ConeOK FS (156 * 2 ^ 54) ccS) (x : PQ) (h1 : 0 ≤ x.2) (h2 : 3 * x.2 ≤ x.1) (h3 : x.1 ≤ 1) (h0 : 0 < x.1) : FS x ≤ Polr PS x := by
  have hb : BoxOK FS (DS : ℕ) cS := by rw [dS]; exact hb
  have hc : ConeOK FS (DS : ℕ) kS := by rw [dS]; exact hc
  have ht : tri x := ⟨h1, h2, h3⟩
  have hD : 0 < DS := by unfold DS; norm_num
  rcases le_total (65536 * x.1) 128 with g0 | g0
  · exact ring_sound cosOK okS hD hc (i := 0) (by norm_num) rgS0 ht h0 (by push_cast; linarith) (by push_cast; linarith)
  rcases le_total (65536 * x.1) 256 with g1 | g1
  · exact ring_sound cosOK okS hD hc (i := 1) (by norm_num) rgS1 ht h0 (by push_cast; linarith) (by push_cast; linarith)
  rcases le_total (65536 * x.1) 384 with g2 | g2
  · exact ring_sound cosOK okS hD hc (i := 2) (by norm_num) rgS2 ht h0 (by push_cast; linarith) (by push_cast; linarith)
  rcases le_total (65536 * x.1) 512 with g3 | g3
  · exact ring_sound cosOK okS hD hc (i := 3) (by norm_num) rgS3 ht h0 (by push_cast; linarith) (by push_cast; linarith)
  rcases le_total (65536 * x.1) 4096 with e0 | e0
  · exact slabs_sound cosOK okS hD hb (h := 1) (s := 1) (a0 := 256) (n := 1792) (by norm_num) (by norm_num) (by norm_num) slS0 ht h0 (by push_cast; linarith) (by push_cast; linarith)
  rcases le_total (65536 * x.1) 27200 with e1 | e1
  · exact slabs_sound cosOK okS hD hb (h := 4) (s := 2) (a0 := 256) (n := 1444) (by norm_num) (by norm_num) (by norm_num) slS1 ht h0 (by push_cast; linarith) (by push_cast; linarith)
  rcases le_total (65536 * x.1) 38080 with e2 | e2
  · exact slabs_sound cosOK okS hD hb (h := 4) (s := 2) (a0 := 1700) (n := 680) (by norm_num) (by norm_num) (by norm_num) slS2 ht h0 (by push_cast; linarith) (by push_cast; linarith)
  rcases le_total (65536 * x.1) 46400 with e3 | e3
  · exact slabs_sound cosOK okS hD hb (h := 4) (s := 2) (a0 := 2380) (n := 520) (by norm_num) (by norm_num) (by norm_num) slS3 ht h0 (by push_cast; linarith) (by push_cast; linarith)
  rcases le_total (65536 * x.1) 53440 with e4 | e4
  · exact slabs_sound cosOK okS hD hb (h := 4) (s := 2) (a0 := 2900) (n := 440) (by norm_num) (by norm_num) (by norm_num) slS4 ht h0 (by push_cast; linarith) (by push_cast; linarith)
  rcases le_total (65536 * x.1) 59840 with e5 | e5
  · exact slabs_sound cosOK okS hD hb (h := 4) (s := 2) (a0 := 3340) (n := 400) (by norm_num) (by norm_num) (by norm_num) slS5 ht h0 (by push_cast; linarith) (by push_cast; linarith)
  exact slabs_sound cosOK okS hD hb (h := 4) (s := 2) (a0 := 3740) (n := 356) (by norm_num) (by norm_num) (by norm_num) slS6 ht h0 (by push_cast; linarith) (by push_cast; linarith)
/-- **the polynomial is above `FB` on the triangle** -/
theorem B_le (hb : BoxOK FB (12 * 2 ^ 58) cvB) (hc : ConeOK FB (12 * 2 ^ 58) ccB) (x : PQ) (h1 : 0 ≤ x.2) (h2 : 3 * x.2 ≤ x.1) (h3 : x.1 ≤ 1) (h0 : 0 < x.1) : FB x ≤ Polr PB x := by
  have hb : BoxOK FB (DB : ℕ) cB := by rw [dB]; exact hb
  have hc : ConeOK FB (DB : ℕ) kB' := by rw [dB]; exact hc
  have ht : tri x := ⟨h1, h2, h3⟩
  have hD : 0 < DB := by unfold DB; norm_num
  rcases le_total (65536 * x.1) 128 with g0 | g0
  · exact ring_sound cosOK okB hD hc (i := 0) (by norm_num) rgB0 ht h0 (by push_cast; linarith) (by push_cast; linarith)
  rcases le_total (65536 * x.1) 256 with g1 | g1
  · exact ring_sound cosOK okB hD hc (i := 1) (by norm_num) rgB1 ht h0 (by push_cast; linarith) (by push_cast; linarith)
  rcases le_total (65536 * x.1) 384 with g2 | g2
  · exact ring_sound cosOK okB hD hc (i := 2) (by norm_num) rgB2 ht h0 (by push_cast; linarith) (by push_cast; linarith)
  rcases le_total (65536 * x.1) 512 with g3 | g3
  · exact ring_sound cosOK okB hD hc (i := 3) (by norm_num) rgB3 ht h0 (by push_cast; linarith) (by push_cast; linarith)
  rcases le_total (65536 * x.1) 4096 with e0 | e0
  · exact slabs_sound cosOK okB hD hb (h := 2) (s := 1) (a0 := 128) (n := 896) (by norm_num) (by norm_num) (by norm_num) slB0 ht h0 (by push_cast; linarith) (by push_cast; linarith)
  exact slabs_sound cosOK okB hD hb (h := 4) (s := 8) (a0 := 64) (n := 960) (by norm_num) (by norm_num) (by norm_num) slB1 ht h0 (by push_cast; linarith) (by push_cast; linarith)

/-- **the series above `s3`** -/
theorem s3_le_ser (hs : PartH.Sym FS) (ha : ∀ r, 0 < r → HasAvg (fun α => FS (circ r α)) (s3 r)) (hb : BoxOK FS (156 * 2 ^ 54) cvS) (hc : ConeOK FS (156 * 2 ^ 54) ccS) :
    ∀ r, 0 < r → s3 r ≤ ser1 (c0S / 2 ^ (24 + 8)) (Bes.toR 8 lS) r := fun r hr => le_ser hs (S_le hb hc) cS_eq lS_eq hr (ha r hr)
/-- **the series above `nb`** -/
theorem nb_le_ser (hs : PartH.Sym FB) (ha : ∀ r, 0 < r → HasAvg (fun α => FB (circ r α)) (nb r)) (hb : BoxOK FB (12 * 2 ^ 58) cvB) (hc : ConeOK FB (12 * 2 ^ 58) ccB) :
    ∀ r, 0 < r → nb r ≤ ser1 (c0B / 2 ^ (24 + 8)) (Bes.toR 8 lB) r := fun r hr => le_ser hs (B_le hb hc) cB_eq lB_eq hr (ha r hr)
/-- the two series have the same shells -/
theorem shells_eq : lS.map Prod.fst = lB.map Prod.fst := by native_decide
end SigmaFifteen.FarR.OneB.Sm
#print axioms SigmaFifteen.FarR.OneB.Sm.s3_le_ser
#print axioms SigmaFifteen.FarR.OneB.Sm.nb_le_ser
