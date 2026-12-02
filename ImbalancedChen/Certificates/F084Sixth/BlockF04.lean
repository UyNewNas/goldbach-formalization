import ImbalancedChen.P5U6ManuscriptGridCertificate

namespace ImbalancedChen.P5U6CausalLevelGeometry

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
theorem sixthGridBlockF04 : sixthGridBlockNumerator false 4 = 103338974250089444911228 := by
  have h (i : Fin 8) :
      sixthGridColumnNumerator false (finProdFinEquiv ((4 : Fin 16), i)) =
      (![13282282009253361333215, 13176601112890097723261, 13071683595655147541287, 12967475974364258465942, 12863816629400023923864, 12760974033841315412201, 12658891149041496393542, 12557249745643744117916] : Fin 8 → ℤ) i := by
    fin_cases i <;> decide +kernel
  simp only [sixthGridBlockNumerator, h]
  decide +kernel

end ImbalancedChen.P5U6CausalLevelGeometry
