import ImbalancedChen.P5U6ManuscriptGridCertificate

namespace ImbalancedChen.P5U6CausalLevelGeometry

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
theorem sixthGridBlockT07 : sixthGridBlockNumerator true 7 = 143118021453542915257980 := by
  have h (i : Fin 8) :
      sixthGridColumnNumerator true (finProdFinEquiv ((7 : Fin 16), i)) =
      (![18232327356201166645424, 18132911162063761790061, 18034319666637974879682, 17936454790744379739337, 17839330031046701712225, 17742966155095242782207, 17647300742406226014911, 17552411549347461694133] : Fin 8 → ℤ) i := by
    fin_cases i <;> decide +kernel
  simp only [sixthGridBlockNumerator, h]
  decide +kernel

end ImbalancedChen.P5U6CausalLevelGeometry
