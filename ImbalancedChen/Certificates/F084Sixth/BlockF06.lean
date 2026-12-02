import ImbalancedChen.P5U6ManuscriptGridCertificate

namespace ImbalancedChen.P5U6CausalLevelGeometry

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
theorem sixthGridBlockF06 : sixthGridBlockNumerator false 6 = 90711677780021578483441 := by
  have h (i : Fin 8) :
      sixthGridColumnNumerator false (finProdFinEquiv ((6 : Fin 16), i)) =
      (![11670494966940070000245, 11574908284712078071654, 11479649866460628537192, 11384854927639191681438, 11290650358927378959537, 11196836825900346615993, 11103575061392742120416, 11010707488049142496966] : Fin 8 → ℤ) i := by
    fin_cases i <;> decide +kernel
  simp only [sixthGridBlockNumerator, h]
  decide +kernel

end ImbalancedChen.P5U6CausalLevelGeometry
