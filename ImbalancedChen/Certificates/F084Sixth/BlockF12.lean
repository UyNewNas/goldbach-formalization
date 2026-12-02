import ImbalancedChen.P5U6ManuscriptGridCertificate

namespace ImbalancedChen.P5U6CausalLevelGeometry

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
theorem sixthGridBlockF12 : sixthGridBlockNumerator false 12 = 57285123055225035166577 := by
  have h (i : Fin 8) :
      sixthGridColumnNumerator false (finProdFinEquiv ((12 : Fin 16), i)) =
      (![7453373400824697555680, 7367297144164880603079, 7281589670846591816886, 7202343857772365486436, 7118339649034938743923, 7034806926710544811220, 6951735775366713237664, 6875636630504302911689] : Fin 8 → ℤ) i := by
    fin_cases i <;> decide +kernel
  simp only [sixthGridBlockNumerator, h]
  decide +kernel

end ImbalancedChen.P5U6CausalLevelGeometry
