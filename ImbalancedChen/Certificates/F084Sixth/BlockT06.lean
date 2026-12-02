import ImbalancedChen.P5U6ManuscriptGridCertificate

namespace ImbalancedChen.P5U6CausalLevelGeometry

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
theorem sixthGridBlockT06 : sixthGridBlockNumerator true 6 = 149534342857711447505092 := by
  have h (i : Fin 8) :
      sixthGridColumnNumerator true (finProdFinEquiv ((6 : Fin 16), i)) =
      (![19056974964267925286912, 18950916657616942884111, 18845724423034302902042, 18741431030484333718023, 18637946736331074611010, 18535315261742267199802, 18433508623700518590718, 18332525160534082312474] : Fin 8 → ℤ) i := by
    fin_cases i <;> decide +kernel
  simp only [sixthGridBlockNumerator, h]
  decide +kernel

end ImbalancedChen.P5U6CausalLevelGeometry
