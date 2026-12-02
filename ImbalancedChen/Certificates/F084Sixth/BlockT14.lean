import ImbalancedChen.P5U6ManuscriptGridCertificate

namespace ImbalancedChen.P5U6CausalLevelGeometry

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
theorem sixthGridBlockT14 : sixthGridBlockNumerator true 14 = 106705932726015280299205 := by
  have h (i : Fin 8) :
      sixthGridColumnNumerator true (finProdFinEquiv ((14 : Fin 16), i)) =
      (![13582605897871903886436, 13512141141806685462228, 13442030779246576810010, 13372223231118138354868, 13302779470543393081235, 13233568621728659976530, 13164611839746967860660, 13095971743952954867238] : Fin 8 → ℤ) i := by
    fin_cases i <;> decide +kernel
  simp only [sixthGridBlockNumerator, h]
  decide +kernel

end ImbalancedChen.P5U6CausalLevelGeometry
