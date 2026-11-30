import ImbalancedChen.P3OriginalU5PhysicalModulusCap
import ImbalancedChen.P5OriginalU5TailSingletonPP

/-! The live signed tail for the original selected U5 policy lies in the
actual complete-modulus range of the rank-one PP estimate. -/

namespace ImbalancedChen.P5OriginalU5CausalFinite

open P2OriginalPairSourceReceiver P2OriginalSelectedPairNativeData
open P2OriginalLowerWholeBoxBranchSelect (CandidateBank)
open P3OriginalU5PhysicalModulusCap (selected_physicalRho_nonzero_modulus_lt_theta)
open scoped Classical

theorem liveClassicalTailModuli_selected_subset_cap
    (R : PairRange) {mesh : ℕ} (bank : CandidateBank mesh)
    (buffer : ℚ) (hb : 0 ≤ buffer) (hb' : buffer ≤ 1 / 1000)
    {β : ℝ} (hβ : 0 < β) (hβ8 : β < 1 / 8)
    (halloc : attachmentNu * β ≤ (buffer : ℝ)) (B : ℝ) {N : ℕ} (hN : 2 ≤ N) :
    liveClassicalTailModuli B N β (selectedPolicy R bank buffer false N) ⊆
      Finset.Icc 1 (Nat.floor ((N : ℝ) ^ (599 / 1000 : ℝ))) := by
  intro q hq
  obtain ⟨hclassical, hnonzero⟩ := Finset.mem_filter.mp hq
  have hphys := (Finset.mem_filter.mp hclassical).1
  have hw := (attachment_gates hN hβ hβ8).2.2
  have hpos := (physicalModuli_data (selectedPolicy R bank buffer false N) hw hphys).1
  have htheta := selected_physicalRho_nonzero_modulus_lt_theta
    R bank buffer hb hb' hβ hβ8 halloc hN hphys hnonzero
  exact Finset.mem_Icc.mpr ⟨hpos, Nat.le_floor (le_of_lt htheta)⟩

end ImbalancedChen.P5OriginalU5CausalFinite
