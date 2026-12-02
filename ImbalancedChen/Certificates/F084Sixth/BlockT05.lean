import ImbalancedChen.P5U6ManuscriptGridCertificate

namespace ImbalancedChen.P5U6CausalLevelGeometry

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
theorem sixthGridBlockT05 : sixthGridBlockNumerator true 5 = 156384522085165235519666 := by
  have h (i : Fin 8) :
      sixthGridColumnNumerator true (finProdFinEquiv ((5 : Fin 16), i)) =
      (![19938941505323351934999, 19825291960986663481054, 19712651385371000207494, 19600984762164616188921, 19490296376513651315977, 19380588132463990409198, 19271820038580657638395, 19163947923761304343628] : Fin 8 → ℤ) i := by
    fin_cases i <;> decide +kernel
  simp only [sixthGridBlockNumerator, h]
  decide +kernel

end ImbalancedChen.P5U6CausalLevelGeometry
