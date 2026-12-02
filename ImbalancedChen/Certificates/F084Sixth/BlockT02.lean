import ImbalancedChen.P5U6ManuscriptGridCertificate

namespace ImbalancedChen.P5U6CausalLevelGeometry

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
theorem sixthGridBlockT02 : sixthGridBlockNumerator true 2 = 180185507092133390343631 := by
  have h (i : Fin 8) :
      sixthGridColumnNumerator true (finProdFinEquiv ((2 : Fin 16), i)) =
      (![23015090704379086414083, 22871602520990307444606, 22729617979242718179493, 22589110835926997298308, 22450046769427145714758, 22312424203284081908699, 22176227818431069708310, 22041386260451983675374] : Fin 8 → ℤ) i := by
    fin_cases i <;> decide +kernel
  simp only [sixthGridBlockNumerator, h]
  decide +kernel

end ImbalancedChen.P5U6CausalLevelGeometry
