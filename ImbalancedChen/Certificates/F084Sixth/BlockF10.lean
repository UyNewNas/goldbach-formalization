import ImbalancedChen.P5U6ManuscriptGridCertificate

namespace ImbalancedChen.P5U6CausalLevelGeometry

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
theorem sixthGridBlockF10 : sixthGridBlockNumerator false 10 = 68058704492557843372524 := by
  have h (i : Fin 8) :
      sixthGridColumnNumerator false (finProdFinEquiv ((10 : Fin 16), i)) =
      (![8803264174307084227090, 8718420947881024920065, 8633727082970642594824, 8549163433445692873654, 8464688086258321109927, 8380556695855463580752, 8296438009614171687530, 8212446062225442378682] : Fin 8 → ℤ) i := by
    fin_cases i <;> decide +kernel
  simp only [sixthGridBlockNumerator, h]
  decide +kernel

end ImbalancedChen.P5U6CausalLevelGeometry
