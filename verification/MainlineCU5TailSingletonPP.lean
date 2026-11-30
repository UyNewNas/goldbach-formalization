import ImbalancedChen.P5OriginalU5TailSingletonPP

open ImbalancedChen ImbalancedChen.P5OriginalU5CausalFinite

example (B : ℝ) (N : ℕ) (β : ℝ) (P : (ℕ × ℕ) → List ℕ → Bool) :
    primitiveClassicalComplement B N β P =
      Part3.primeProductSignedError 1 N N (liveClassicalTailModuli B N β P)
        (physicalRho N β P) (P5S1SingletonPP.singletonWeight N (fun _ => 1)) :=
  primitiveClassicalComplement_eq_singletonPP B N β P

#print axioms primitiveClassicalComplement_eq_singletonPP
