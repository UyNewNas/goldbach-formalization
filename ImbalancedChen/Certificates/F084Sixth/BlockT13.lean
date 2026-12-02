import ImbalancedChen.P5U6ManuscriptGridCertificate

namespace ImbalancedChen.P5U6CausalLevelGeometry

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
theorem sixthGridBlockT13 : sixthGridBlockNumerator true 13 = 111235310247004696440474 := by
  have h (i : Fin 8) :
      sixthGridColumnNumerator true (finProdFinEquiv ((13 : Fin 16), i)) =
      (![14157884732260735954171, 14084788137866237147662, 14012011825092028678198, 13939587908546169815396, 13867515912344182091772, 13795750093686381720667, 13724418764891834579526, 13653352872317126453082] : Fin 8 → ℤ) i := by
    fin_cases i <;> decide +kernel
  simp only [sixthGridBlockNumerator, h]
  decide +kernel

end ImbalancedChen.P5U6CausalLevelGeometry
