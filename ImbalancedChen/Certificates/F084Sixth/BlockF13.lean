import ImbalancedChen.P5U6ManuscriptGridCertificate

namespace ImbalancedChen.P5U6CausalLevelGeometry

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
theorem sixthGridBlockF13 : sixthGridBlockNumerator false 13 = 52177518785068837814105 := by
  have h (i : Fin 8) :
      sixthGridColumnNumerator false (finProdFinEquiv ((13 : Fin 16), i)) =
      (![6794068946643573266857, 6713128652697918596296, 6638965292646227221269, 6559353705016175618934, 6480287355578460844614, 6408086580635215382166, 6330439743457245825832, 6253188508394021058137] : Fin 8 → ℤ) i := by
    fin_cases i <;> decide +kernel
  simp only [sixthGridBlockNumerator, h]
  decide +kernel

end ImbalancedChen.P5U6CausalLevelGeometry
