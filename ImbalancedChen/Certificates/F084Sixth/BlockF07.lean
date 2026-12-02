import ImbalancedChen.P5U6ManuscriptGridCertificate

namespace ImbalancedChen.P5U6CausalLevelGeometry

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
theorem sixthGridBlockF07 : sixthGridBlockNumerator false 7 = 84792089526608562831740 := by
  have h (i : Fin 8) :
      sixthGridColumnNumerator false (finProdFinEquiv ((7 : Fin 16), i)) =
      (![10918143800824295458058, 10826238267657556381136, 10734671324822618061637, 10643419562214758959190, 10552612991238280198766, 10462219057294589417849, 10372232083155712472415, 10282552439400751882689] : Fin 8 → ℤ) i := by
    fin_cases i <;> decide +kernel
  simp only [sixthGridBlockNumerator, h]
  decide +kernel

end ImbalancedChen.P5U6CausalLevelGeometry
