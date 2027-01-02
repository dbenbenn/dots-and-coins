import Solutions.Sigma15R.OneSumDat
/-! # One far partner: runs: cones, `nb` -/
set_option autoImplicit false
namespace SigmaFifteen.FarR.OneB.Sm
theorem rgS0 : ring kS PS DS 0 = true := by native_decide
theorem rgS1 : ring kS PS DS 1 = true := by native_decide
theorem rgS2 : ring kS PS DS 2 = true := by native_decide
theorem rgS3 : ring kS PS DS 3 = true := by native_decide
theorem rgB0 : ring kB' PB DB 0 = true := by native_decide
theorem rgB1 : ring kB' PB DB 1 = true := by native_decide
theorem rgB2 : ring kB' PB DB 2 = true := by native_decide
theorem rgB3 : ring kB' PB DB 3 = true := by native_decide
theorem slB0 : slabs cB PB DB 2 1 128 896 = true := by native_decide
theorem slB1 : slabs cB PB DB 4 8 64 960 = true := by native_decide
end SigmaFifteen.FarR.OneB.Sm
