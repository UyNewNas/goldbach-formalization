import ImbalancedChen.P5U6ManuscriptGridCertificate

namespace ImbalancedChen.P5U6CausalLevelGeometry

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
theorem sixthGridBlockF08 : sixthGridBlockNumerator false 8 = 79071384093104428427719 := by
  have h (i : Fin 8) :
      sixthGridColumnNumerator false (finProdFinEquiv ((8 : Fin 16), i)) =
      (![10193082045614008159755, 10104193493538536040551, 10015611430764917769220, 9927144858275786954232, 9839096723773644057514, 9751438167687476424029, 9663991286558122369932, 9576826086891936652486] : Fin 8 → ℤ) i := by
    fin_cases i <;> decide +kernel
  simp only [sixthGridBlockNumerator, h]
  decide +kernel

end ImbalancedChen.P5U6CausalLevelGeometry
