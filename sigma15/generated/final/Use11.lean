import Par0
import Par1
import Par2
import Par3
import Par4
import Par5
import Par6
import Par7
import Par8
import Par9
import Par10
import Par11
import Par12
import Par13
import Par14
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option autoImplicit false
namespace SigmaFifteen.Sto
open Data
def KP : List (RK × Bool × Bool) := KP0 ++ KP1 ++ KP2 ++ KP3 ++ KP4 ++ KP5 ++ KP6 ++ KP7 ++ KP8 ++ KP9 ++ KP10 ++ KP11 ++ KP12 ++ KP13 ++ KP14
theorem pKP : ∀ k ∈ KP, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := by
  intro k hk; unfold KP at hk
  simp only [List.mem_append] at hk
  rcases hk with ((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
  · exact pKP0 k h
  · exact pKP1 k h
  · exact pKP2 k h
  · exact pKP3 k h
  · exact pKP4 k h
  · exact pKP5 k h
  · exact pKP6 k h
  · exact pKP7 k h
  · exact pKP8 k h
  · exact pKP9 k h
  · exact pKP10 k h
  · exact pKP11 k h
  · exact pKP12 k h
  · exact pKP13 k h
  · exact pKP14 k h
def C11 : List (ℕ × ℕ) := [(1, 1), (2, 1), (3, 1), (4, 1), (4, 4), (48, 22), (132, 63), (133, 63), (133, 132), (134, 132), (262, 190), (262, 229), (262, 230), (262, 231), (262, 232), (262, 233), (262, 234), (262, 235), (262, 236), (262, 237), (262, 238), (262, 240), (262, 241), (262, 243), (262, 244), (262, 245), (262, 247), (262, 248), (262, 249), (262, 250), (262, 251), (262, 252), (262, 253), (262, 254), (262, 255), (262, 256), (262, 257), (276, 206), (473, 420), (473, 423), (473, 429), (473, 465), (473, 471), (473, 472), (473, 473)] ++ OneDC2_49.C ++ OneCA2_31.C ++ OneDE2_59.C ++ OneCA2_32.C ++ OneDE2_58.C ++ OneCB2_35.C ++ OneDD2_53.C ++ OneDE2_57.C ++ OneCC2_44.C ++ OneBA1_5.C ++ OneCC2_43.C ++ OneDE3_60.C ++ OneBB3_21.C ++ OneDC4_51.C ++ OneCB3_37.C ++ OneBB4x_28.C ++ OneCB3y_38.C ++ OneDC5_52.C ++ OneBB2_16.C ++ OneBA2_7.C ++ OneDD4_55.C ++ OneCC4_47.C ++ OneBA2x_8.C ++ OneBB3x_22.C ++ OneCB2y_36.C ++ OneBB1x_12.C ++ OneBB2x_18.C ++ OneDC3_50.C ++ OneCB4y_40.C ++ OneBB4y_29.C ++ OneBB4_27.C ++ OneCB5_41.C ++ OneDD3_54.C ++ OneCB4_39.C ++ OneBB3y_23.C ++ OneDD5_56.C ++ OneBB2y_19.C ++ OneBB4z_30.C ++ OneBB1y_13.C ++ OneCB5y_42.C ++ OneBA3x_10.C ++ OneBB3z_24.C ++ OneBB2z_20.C ++ OneBB2_17.C ++ OneBB1_11f.C ++ OneBB1_11g.C ++ OnePDE3a.C ++ OnePDC2a.C ++ OnePDC2b.C ++ OneP3BB2x.C ++ OneP3CB3.C ++ OneP3BB2.C ++ OneP3CB5y.C ++ OneP3BB4x.C ++ OneP3BB3.C ++ OneP3CB2.C ++ OneP4BB4y.C ++ OneP5BB2.C ++ OneP5BB1y.C ++ OneP4BB4z.C ++ OneP5DC3.C ++ OneP5DD3.C ++ OneP4BB4x.C ++ OneQ5DC3.C ++ OneP6DC3.C ++ OneQ6DC3.C ++ OneP7_2.C ++ OneP7_7.C ++ OneP7_6.C ++ OneP8_0.C ++ OneR11BB4za.C ++ OneR11BB3.C ++ OneR11BB4y_l3.C ++ OneR11BB4x_l2.C ++ OneR11BB4zc_l3.C ++ OneR12DCa.C ++ OneR11DE3.C ++ OneR12DCb.C ++ OneR17DC.C ++ OneR21CB.C ++ OneR22CB_l2.C
def S11 : List ℕ := [] ++ OneDC2_49.S ++ OneCA2_31.S ++ OneDE2_59.S ++ OneCA2_32.S ++ OneDE2_58.S ++ OneCB2_35.S ++ OneDD2_53.S ++ OneDE2_57.S ++ OneCC2_44.S ++ OneBA1_5.S ++ OneCC2_43.S ++ OneDE3_60.S ++ OneBB3_21.S ++ OneDC4_51.S ++ OneCB3_37.S ++ OneBB4x_28.S ++ OneCB3y_38.S ++ OneDC5_52.S ++ OneBB2_16.S ++ OneBA2_7.S ++ OneDD4_55.S ++ OneCC4_47.S ++ OneBA2x_8.S ++ OneBB3x_22.S ++ OneCB2y_36.S ++ OneBB1x_12.S ++ OneBB2x_18.S ++ OneDC3_50.S ++ OneCB4y_40.S ++ OneBB4y_29.S ++ OneBB4_27.S ++ OneCB5_41.S ++ OneDD3_54.S ++ OneCB4_39.S ++ OneBB3y_23.S ++ OneDD5_56.S ++ OneBB2y_19.S ++ OneBB4z_30.S ++ OneBB1y_13.S ++ OneCB5y_42.S ++ OneBA3x_10.S ++ OneBB3z_24.S ++ OneBB2z_20.S ++ OneBB2_17.S ++ OneBB1_11f.S ++ OneBB1_11g.S ++ OnePDE3a.S ++ OnePDC2a.S ++ OnePDC2b.S ++ OneP3BB2x.S ++ OneP3CB3.S ++ OneP3BB2.S ++ OneP3CB5y.S ++ OneP3BB4x.S ++ OneP3BB3.S ++ OneP3CB2.S ++ OneP4BB4y.S ++ OneP5BB2.S ++ OneP5BB1y.S ++ OneP4BB4z.S ++ OneP5DC3.S ++ OneP5DD3.S ++ OneP4BB4x.S ++ OneQ5DC3.S ++ OneP6DC3.S ++ OneQ6DC3.S ++ OneP7_2.S ++ OneP7_7.S ++ OneP7_6.S ++ OneP8_0.S ++ OneR11BB4za.S ++ OneR11BB3.S ++ OneR11BB4y_l3.S ++ OneR11BB4x_l2.S ++ OneR11BB4zc_l3.S ++ OneR12DCa.S ++ OneR11DE3.S ++ OneR12DCb.S ++ OneR17DC.S ++ OneR21CB.S ++ OneR22CB_l2.S
theorem vK : covK raw.tab.sp KP C11 S11 = true := by native_decide
theorem c11 : ∀ c ∈ C11, Cell 12 One.b15 One.q15 raw.tab c.1 c.2 := (covK_ok vK pKP).1
theorem s11 : ∀ c ∈ S11, Strip 12 One.b15 One.q15 raw.tab c := (covK_ok vK pKP).2
end SigmaFifteen.Sto
#print axioms SigmaFifteen.Sto.c11
