import ImbalancedChen.P5U6ManuscriptGridCertificate

namespace ImbalancedChen.P5U6CausalLevelGeometry

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
theorem sixthGridBlockF00 : sixthGridBlockNumerator false 0 = 133478286309623983172000 := by
  have h (i : Fin 8) :
      sixthGridColumnNumerator false (finProdFinEquiv ((0 : Fin 16), i)) =
      (![17163484304882214551447, 17023910747653285433121, 16885814318903780134376, 16749078316654663830537, 16613680535157275040284, 16479628826337849348584, 16347016365034490961217, 16215672895000423872434] : Fin 8 → ℤ) i := by
    fin_cases i <;> decide +kernel
  simp only [sixthGridBlockNumerator, h]
  decide +kernel

end ImbalancedChen.P5U6CausalLevelGeometry
