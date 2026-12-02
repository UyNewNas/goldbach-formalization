import ImbalancedChen.P5U6ManuscriptGridCertificate

namespace ImbalancedChen.P5U6CausalLevelGeometry

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
theorem sixthGridBlockT09 : sixthGridBlockNumerator true 9 = 131386840370545931551466 := by
  have h (i : Fin 8) :
      sixthGridColumnNumerator true (finProdFinEquiv ((9 : Fin 16), i)) =
      (![16728445028758488255668, 16640090230172643379408, 16552360206557781529458, 16465213304916289100238, 16378616738403646917930, 16292623644267200785476, 16207186894757712125131, 16122304322712169458157] : Fin 8 → ℤ) i := by
    fin_cases i <;> decide +kernel
  simp only [sixthGridBlockNumerator, h]
  decide +kernel

end ImbalancedChen.P5U6CausalLevelGeometry
