import ImbalancedChen.P5OriginalU5NormalizedClassical
import ImbalancedChen.SingletonPrimeProductTransportP5

/-! The unpaid complete-modulus range is the rank-one prime-product error
with the original U5 coefficient and the inclusive prime prefix. -/

namespace ImbalancedChen.P5OriginalU5CausalFinite

noncomputable section

open scoped Classical BigOperators
open MathlibNt.SieveTheory.LiuWeight (panModulusCutoff)

def liveClassicalTailModuli (B : ℝ) (N : ℕ) (β : ℝ)
    (P : (ℕ × ℕ) → List ℕ → Bool) : Finset ℕ :=
  ((physicalModuli N β P).filter (fun q => panModulusCutoff N B < q)).filter
    (fun q => physicalRho N β P q ≠ 0)

/-- Deleting zero coefficients preserves the signed primitive sum. The
rank-one labels keep exactly the original prime source and coprime mean. -/
theorem primitiveClassicalComplement_eq_singletonPP (B : ℝ) (N : ℕ) (β : ℝ)
    (P : (ℕ × ℕ) → List ℕ → Bool) :
    primitiveClassicalComplement B N β P =
      Part3.primeProductSignedError 1 N N (liveClassicalTailModuli B N β P)
        (physicalRho N β P) (P5S1SingletonPP.singletonWeight N (fun _ => 1)) := by
  rw [P5S1SingletonPP.primeProductSignedError_singleton_eq, primitiveClassicalComplement]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro q hq hnot
  have hz : physicalRho N β P q = 0 := by
    by_contra hne
    exact hnot (Finset.mem_filter.mpr ⟨hq, hne⟩)
  rw [hz, zero_mul]

end

end ImbalancedChen.P5OriginalU5CausalFinite
