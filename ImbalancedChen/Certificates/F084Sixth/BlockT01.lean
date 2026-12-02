import ImbalancedChen.P5U6ManuscriptGridCertificate

namespace ImbalancedChen.P5U6CausalLevelGeometry

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
theorem sixthGridBlockT01 : sixthGridBlockNumerator true 1 = 189471340430088909780072 := by
  have h (i : Fin 8) :
      sixthGridColumnNumerator true (finProdFinEquiv ((1 : Fin 16), i)) =
      (![24218275221082562382221, 24062598327344518320248, 23908452278315470475128, 23755792231345568152871, 23604583021772783670134, 23454863281227672267335, 23306687382957729342659, 23160088686042605169476] : Fin 8 → ℤ) i := by
    fin_cases i <;> decide +kernel
  simp only [sixthGridBlockNumerator, h]
  decide +kernel

end ImbalancedChen.P5U6CausalLevelGeometry
