import ImbalancedChen.P5U6ManuscriptGridCertificate

namespace ImbalancedChen.P5U6CausalLevelGeometry

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
theorem sixthGridBlockT15 : sixthGridBlockNumerator true 15 = 102329463310678538794855 := by
  have h (i : Fin 8) :
      sixthGridColumnNumerator true (finProdFinEquiv ((15 : Fin 16), i)) =
      (![13027616365103956460163, 12959532171183430580239, 12891781580728096403413, 12824196438213316786045, 12756901987506172395181, 12689858674371839847411, 12623063906384407746904, 12556512187187318575499] : Fin 8 → ℤ) i := by
    fin_cases i <;> decide +kernel
  simp only [sixthGridBlockNumerator, h]
  decide +kernel

end ImbalancedChen.P5U6CausalLevelGeometry
