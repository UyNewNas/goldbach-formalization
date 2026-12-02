import ImbalancedChen.P5U6ManuscriptGridCertificate

namespace ImbalancedChen.P5U6CausalLevelGeometry

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
theorem sixthGridBlockF14 : sixthGridBlockNumerator false 14 = 47414714432677666284039 := by
  have h (i : Fin 8) :
      sixthGridColumnNumerator false (finProdFinEquiv ((14 : Fin 16), i)) =
      (![6182788133430082196555, 6107091277120742673311, 6031827942441364387647, 5962989118170779141111, 5889140109560149246488, 5815754122715420653441, 5748667494106731530018, 5676456235132396455468] : Fin 8 → ℤ) i := by
    fin_cases i <;> decide +kernel
  simp only [sixthGridBlockNumerator, h]
  decide +kernel

end ImbalancedChen.P5U6CausalLevelGeometry
