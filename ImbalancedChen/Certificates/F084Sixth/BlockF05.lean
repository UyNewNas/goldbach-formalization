import ImbalancedChen.P5U6ManuscriptGridCertificate

namespace ImbalancedChen.P5U6CausalLevelGeometry

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
theorem sixthGridBlockF05 : sixthGridBlockNumerator false 5 = 96876621513785369454028 := by
  have h (i : Fin 8) :
      sixthGridColumnNumerator false (finProdFinEquiv ((5 : Fin 16), i)) =
      (![12456285646241713212424, 12356089933227447770355, 12256428879780959332194, 12157367729077193428127, 12058887730631574989460, 11960954938844574543083, 11863725752857901878738, 11766880903124004299647] : Fin 8 → ℤ) i := by
    fin_cases i <;> decide +kernel
  simp only [sixthGridBlockNumerator, h]
  decide +kernel

end ImbalancedChen.P5U6CausalLevelGeometry
