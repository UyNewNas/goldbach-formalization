import ImbalancedChen.P5OriginalU5SelectedTailSupport

open ImbalancedChen ImbalancedChen.P5OriginalU5CausalFinite
open ImbalancedChen.P2OriginalPairSourceReceiver ImbalancedChen.P2OriginalSelectedPairNativeData
open ImbalancedChen.P2OriginalLowerWholeBoxBranchSelect (CandidateBank)

example (R : PairRange) {mesh : ℕ} (bank : CandidateBank mesh)
    (buffer : ℚ) (hb : 0 ≤ buffer) (hb' : buffer ≤ 1 / 1000)
    {β : ℝ} (hβ : 0 < β) (hβ8 : β < 1 / 8)
    (halloc : attachmentNu * β ≤ (buffer : ℝ)) (B : ℝ) {N : ℕ} (hN : 2 ≤ N) :
    liveClassicalTailModuli B N β (selectedPolicy R bank buffer false N) ⊆
      Finset.Icc 1 (Nat.floor ((N : ℝ) ^ (599 / 1000 : ℝ))) :=
  liveClassicalTailModuli_selected_subset_cap R bank buffer hb hb' hβ hβ8 halloc B hN

#print axioms liveClassicalTailModuli_selected_subset_cap
