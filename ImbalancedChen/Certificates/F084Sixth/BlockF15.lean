import ImbalancedChen.P5U6ManuscriptGridCertificate

namespace ImbalancedChen.P5U6CausalLevelGeometry

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
theorem sixthGridBlockF15 : sixthGridBlockNumerator false 15 = 42949257759774601622936 := by
  have h (i : Fin 8) :
      sixthGridColumnNumerator false (finProdFinEquiv ((15 : Fin 16), i)) =
      (![5604853673327753517210, 5539511980090752035750, 5469135230450098435484, 5399069128710948503179, 5335375886778887025952, 5266755365399095335862, 5198406790903769182173, 5136149704113297587326] : Fin 8 → ℤ) i := by
    fin_cases i <;> decide +kernel
  simp only [sixthGridBlockNumerator, h]
  decide +kernel

end ImbalancedChen.P5U6CausalLevelGeometry
