import ImbalancedChen.P5U6ManuscriptGridCertificate

namespace ImbalancedChen.P5U6CausalLevelGeometry

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
theorem sixthGridBlockT12 : sixthGridBlockNumerator true 12 = 115941031681467319039272 := by
  have h (i : Fin 8) :
      sixthGridColumnNumerator true (finProdFinEquiv ((12 : Fin 16), i)) =
      (![14756612766328052372007, 14680373727385034314065, 14604608224859349303557, 14529158188293973954459, 14454132539594510038126, 14379503242610204646467, 14305258237242493201033, 14231384755153701209558] : Fin 8 → ℤ) i := by
    fin_cases i <;> decide +kernel
  simp only [sixthGridBlockNumerator, h]
  decide +kernel

end ImbalancedChen.P5U6CausalLevelGeometry
