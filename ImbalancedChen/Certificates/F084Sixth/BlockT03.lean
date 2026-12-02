import ImbalancedChen.P5U6ManuscriptGridCertificate

namespace ImbalancedChen.P5U6CausalLevelGeometry

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
theorem sixthGridBlockT03 : sixthGridBlockNumerator true 3 = 171634870874976434092741 := by
  have h (i : Fin 8) :
      sixthGridColumnNumerator true (finProdFinEquiv ((3 : Fin 16), i)) =
      (![21907892949644414277637, 21775745024275499533137, 21644903515132967135152, 21515367884848535148600, 21387093746002484256062, 21260037066265194439752, 21134224000286907097937, 21009606688520432204464] : Fin 8 → ℤ) i := by
    fin_cases i <;> decide +kernel
  simp only [sixthGridBlockNumerator, h]
  decide +kernel

end ImbalancedChen.P5U6CausalLevelGeometry
