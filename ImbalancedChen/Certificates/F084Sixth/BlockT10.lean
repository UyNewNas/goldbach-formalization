import ImbalancedChen.P5U6ManuscriptGridCertificate

namespace ImbalancedChen.P5U6CausalLevelGeometry

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
theorem sixthGridBlockT10 : sixthGridBlockNumerator true 10 = 125986927228439263031372 := by
  have h (i : Fin 8) :
      sixthGridColumnNumerator true (finProdFinEquiv ((10 : Fin 16), i)) =
      (![16037974113223313479296, 15954206908524626942909, 15870944491696215759765, 15788209896888986132219, 15705981169459475691949, 15624226703186700513917, 15543041790994899825544, 15462342154465044685773] : Fin 8 → ℤ) i := by
    fin_cases i <;> decide +kernel
  simp only [sixthGridBlockNumerator, h]
  decide +kernel

end ImbalancedChen.P5U6CausalLevelGeometry
