import ImbalancedChen.P5U6ManuscriptGridCertificate

namespace ImbalancedChen.P5U6CausalLevelGeometry

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
theorem sixthGridBlockT00 : sixthGridBlockNumerator true 0 = 199544718398100623617623 := by
  have h (i : Fin 8) :
      sixthGridColumnNumerator true (finProdFinEquiv ((0 : Fin 16), i)) =
      (![25522709845724271327996, 25353560581691479421702, 25186239613143034827158, 25020691965033407894895, 24856903044955841171698, 24694779945209411800345, 24534329597020606242033, 24375503805322570931796] : Fin 8 → ℤ) i := by
    fin_cases i <;> decide +kernel
  simp only [sixthGridBlockNumerator, h]
  decide +kernel

end ImbalancedChen.P5U6CausalLevelGeometry
