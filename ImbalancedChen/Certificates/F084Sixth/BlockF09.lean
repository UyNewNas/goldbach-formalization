import ImbalancedChen.P5U6ManuscriptGridCertificate

namespace ImbalancedChen.P5U6CausalLevelGeometry

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
theorem sixthGridBlockF09 : sixthGridBlockNumerator false 9 = 73506803221514723547950 := by
  have h (i : Fin 8) :
      sixthGridColumnNumerator false (finProdFinEquiv ((9 : Fin 16), i)) =
      (![9489840839033817398754, 9403254414045902926019, 9316949866589725133499, 9230735738482895376316, 9144747543448872296665, 9059221450304820860533, 8973672805981817492434, 8888380563626872063730] : Fin 8 → ℤ) i := by
    fin_cases i <;> decide +kernel
  simp only [sixthGridBlockNumerator, h]
  decide +kernel

end ImbalancedChen.P5U6CausalLevelGeometry
