import ImbalancedChen.P3OriginalU5PhysicalModulusCap

open ImbalancedChen ImbalancedChen.P5OriginalU5CausalFinite
open ImbalancedChen.P2OriginalPairSourceReceiver (PairRange)
open ImbalancedChen.P2OriginalLowerWholeBoxBranchSelect (CandidateBank)
open ImbalancedChen.P2OriginalSelectedPairNativeData (selectedPolicy)
open ImbalancedChen.P3OriginalU5PhysicalModulusCap

example (R : PairRange) {mesh : ℕ} (bank : CandidateBank mesh)
    (buffer : ℚ) (hb : 0 ≤ buffer) (hb' : buffer ≤ 1 / 1000)
    {β : ℝ} (hβ : 0 < β) (hβ8 : β < 1 / 8)
    (halloc : attachmentNu * β ≤ (buffer : ℝ)) {N : ℕ} (hN : 2 ≤ N) {q : ℕ}
    (hq : q ∈ physicalModuli N β (selectedPolicy R bank buffer false N))
    (hρ : physicalRho N β (selectedPolicy R bank buffer false N) q ≠ 0) :
    (q : ℝ) < (N : ℝ) ^ (599 / 1000 : ℝ) :=
  selected_physicalRho_nonzero_modulus_lt_theta R bank buffer hb hb' hβ hβ8 halloc hN hq hρ

#print axioms selected_physicalRho_nonzero_modulus_lt_theta
