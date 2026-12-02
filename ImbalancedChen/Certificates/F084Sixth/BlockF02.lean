import ImbalancedChen.P5U6ManuscriptGridCertificate

namespace ImbalancedChen.P5U6CausalLevelGeometry

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
theorem sixthGridBlockF02 : sixthGridBlockNumerator false 2 = 117399022240433195844984 := by
  have h (i : Fin 8) :
      sixthGridColumnNumerator false (finProdFinEquiv ((2 : Fin 16), i)) =
      (![15087193507715664551987, 14967339428330059653228, 14848665127438207278581, 14730881146815116931047, 14613983173014354723855, 14498239741851757985978, 14383355409031646074105, 14269364706236388646203] : Fin 8 → ℤ) i := by
    fin_cases i <;> decide +kernel
  simp only [sixthGridBlockNumerator, h]
  decide +kernel

end ImbalancedChen.P5U6CausalLevelGeometry
