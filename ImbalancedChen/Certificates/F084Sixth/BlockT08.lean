import ImbalancedChen.P5U6ManuscriptGridCertificate

namespace ImbalancedChen.P5U6CausalLevelGeometry

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
theorem sixthGridBlockT08 : sixthGridBlockNumerator true 8 = 137084056646352709730512 := by
  have h (i : Fin 8) :
      sixthGridColumnNumerator true (finProdFinEquiv ((8 : Fin 16), i)) =
      (![17458193730868861953287, 17364659242712062822761, 17271797514750624368651, 17179603678632353793197, 17088088811477579923375, 16997259924375937832636, 16907034041814201689103, 16817419701721087347502] : Fin 8 → ℤ) i := by
    fin_cases i <;> decide +kernel
  simp only [sixthGridBlockNumerator, h]
  decide +kernel

end ImbalancedChen.P5U6CausalLevelGeometry
