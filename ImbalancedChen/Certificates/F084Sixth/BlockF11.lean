import ImbalancedChen.P5U6ManuscriptGridCertificate

namespace ImbalancedChen.P5U6CausalLevelGeometry

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
theorem sixthGridBlockF11 : sixthGridBlockNumerator false 11 = 62674747797943148605949 := by
  have h (i : Fin 8) :
      sixthGridColumnNumerator false (finProdFinEquiv ((11 : Fin 16), i)) =
      (![8128586334114359722309, 8044871027858202221916, 7961264186431173786674, 7877717091888694561303, 7794176849523923147038, 7710925013306194359682, 7622552825720896908433, 7534654469099703898594] : Fin 8 → ℤ) i := by
    fin_cases i <;> decide +kernel
  simp only [sixthGridBlockNumerator, h]
  decide +kernel

end ImbalancedChen.P5U6CausalLevelGeometry
