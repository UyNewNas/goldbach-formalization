import ImbalancedChen.P5U6ManuscriptGridCertificate

namespace ImbalancedChen.P5U6CausalLevelGeometry

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
theorem sixthGridBlockT04 : sixthGridBlockNumerator true 4 = 163728325795958320552417 := by
  have h (i : Fin 8) :
      sixthGridColumnNumerator true (finProdFinEquiv ((4 : Fin 16), i)) =
      (![20886160906886570121203, 20763888370318494778667, 20642772251015399566210, 20522758128134940822954, 20403856911414277385204, 20286035364515274642875, 20169271599801136564340, 20053582263872226670964] : Fin 8 → ℤ) i := by
    fin_cases i <;> decide +kernel
  simp only [sixthGridBlockNumerator, h]
  decide +kernel

end ImbalancedChen.P5U6CausalLevelGeometry
