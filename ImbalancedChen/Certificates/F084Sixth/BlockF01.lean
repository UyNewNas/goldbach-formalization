import ImbalancedChen.P5U6ManuscriptGridCertificate

namespace ImbalancedChen.P5U6CausalLevelGeometry

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
theorem sixthGridBlockF01 : sixthGridBlockNumerator false 1 = 125142008613887065670036 := by
  have h (i : Fin 8) :
      sixthGridColumnNumerator false (finProdFinEquiv ((1 : Fin 16), i)) =
      (![16085444514641200565539, 15956591678474284937069, 15829054201802704346516, 15702533385444954854509, 15577190904647282623484, 15453050125665946127013, 15330027765094676665867, 15208116038116015550039] : Fin 8 → ℤ) i := by
    fin_cases i <;> decide +kernel
  simp only [sixthGridBlockNumerator, h]
  decide +kernel

end ImbalancedChen.P5U6CausalLevelGeometry
