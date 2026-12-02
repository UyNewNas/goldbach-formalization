import ImbalancedChen.P5U6ManuscriptGridCertificate

namespace ImbalancedChen.P5U6CausalLevelGeometry

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
theorem sixthGridBlockF03 : sixthGridBlockNumerator false 3 = 110157387511847642423347 := by
  have h (i : Fin 8) :
      sixthGridColumnNumerator false (finProdFinEquiv ((3 : Fin 16), i)) =
      (![14156314055425403332782, 14044112437396340433730, 13932873113532738999312, 13822481924483508636451, 13712763868222334442255, 13603991677481131179118, 13496054347619806059176, 13388796087686379340523] : Fin 8 → ℤ) i := by
    fin_cases i <;> decide +kernel
  simp only [sixthGridBlockNumerator, h]
  decide +kernel

end ImbalancedChen.P5U6CausalLevelGeometry
