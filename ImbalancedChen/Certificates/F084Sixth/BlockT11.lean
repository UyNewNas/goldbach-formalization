import ImbalancedChen.P5U6ManuscriptGridCertificate

namespace ImbalancedChen.P5U6CausalLevelGeometry

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
theorem sixthGridBlockT11 : sixthGridBlockNumerator true 11 = 120848835647126043454811 := by
  have h (i : Fin 8) :
      sixthGridColumnNumerator true (finProdFinEquiv ((11 : Fin 16), i)) =
      (![15382087709108282470908, 15302321983775378529627, 15222991862607075484600, 15144145468672266048871, 15065789827207736265080, 14987875091634066618684, 14910361543897217563008, 14833262160224020474033] : Fin 8 → ℤ) i := by
    fin_cases i <;> decide +kernel
  simp only [sixthGridBlockNumerator, h]
  decide +kernel

end ImbalancedChen.P5U6CausalLevelGeometry
