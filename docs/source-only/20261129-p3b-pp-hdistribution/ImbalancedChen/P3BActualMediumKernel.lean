import ImbalancedChen.Part3PrimeProductChartTransfer

/-! The native medium row is the same complete-product kernel at the
physical target. Both forms retain the primitive coprime mean. -/

namespace ImbalancedChen.P3BActualMediumKernel

noncomputable section
open Classical Finset Part3
open scoped BigOperators

def mediumProductMass (d : MediumAtom) : ℕ → ℂ :=
  finiteProductMass (d.alphaCarrier ×ˢ d.betaCarrier) (fun t => t.1 * t.2)
    (fun t => d.alpha t.1 * d.beta t.2)

theorem discrepancy_eq_finiteProductKernel (d : MediumAtom) (N q : ℕ)
    (hResidue : d.residue = (N : ℤ)) :
    d.discrepancy q = ∑ n ∈ d.alphaCarrier, ∑ m ∈ d.betaCarrier,
      d.alpha n * d.beta m * finiteProductKernel q N (n * m) := by
  unfold MediumAtom.discrepancy
  apply sum_congr rfl
  intro n _
  apply sum_congr rfl
  intro m _
  have hCongruence :
      (((n * m : ℕ) : ℤ) % (q : ℤ) = (N : ℤ) % (q : ℤ)) ↔ n * m ≡ N [MOD q] :=
    Int.natCast_modEq_iff
  simp only [hResidue, hCongruence, finiteProductKernel]

theorem finiteProductSignedError_mediumProductMass (d : MediumAtom) (B Q : Finset ℕ)
    (N : ℕ) (rho : ℕ → ℂ) (hResidue : d.residue = (N : ℤ))
    (hB : ∀ n ∈ d.alphaCarrier, ∀ m ∈ d.betaCarrier,
      d.alpha n * d.beta m ≠ 0 → n * m ∈ B) :
    finiteProductSignedError B Q N rho (mediumProductMass d) = ∑ q ∈ Q, rho q * d.discrepancy q := by
  unfold mediumProductMass
  rw [finiteProductSignedError_fibres _ _ _ _ _ _ _ (fun t ht hz =>
    hB t.1 (mem_product.mp ht).1 t.2 (mem_product.mp ht).2 hz)]
  apply sum_congr rfl
  intro q _
  rw [discrepancy_eq_finiteProductKernel d N q hResidue, sum_product]

end
end ImbalancedChen.P3BActualMediumKernel
