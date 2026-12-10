import ImbalancedChen.P5ActualHBSelectedLogNormalization

namespace ImbalancedChen.P5Z.ActualHBSelectedTensor
noncomputable section
open Classical
open scoped BigOperators
open LiteralHeathBrownOccurrenceWords ActualRoughHeathBrownWords
open HBRightClosedDyadicRoles ActualHBDyadicOccurrenceFamily
open ActualHBMediumBranchPartition SmoothChartHBDyadicPartition
open ActualHBSelectedMediumRole ActualHBSelectedLogNormalization
open ImbalancedChen.Part3

/-- Delete the SAME occurrence in all three ordered lists, without
identifying repeated values or changing the order of the complement. -/
private theorem assigned_split (z y : ℝ) (i : ℕ) :
    ∀ (rs : List Role) (bs : List Block) (ps : List ℕ)
      (hr : i < rs.length) (hb : i < bs.length) (hp : i < ps.length),
      assignedWeight z y rs bs ps =
        blockValue z y rs[i] bs[i] ps[i] *
          assignedWeight z y (rs.eraseIdx i) (bs.eraseIdx i) (ps.eraseIdx i) := by
  induction i with
  | zero =>
    intro rs bs ps hr hb hp
    cases rs with
    | nil => simp at hr
    | cons r rs =>
      cases bs with
      | nil => simp at hb
      | cons b bs =>
        cases ps with
        | nil => simp at hp
        | cons p ps => rfl
  | succ i ih =>
    intro rs bs ps hr hb hp
    cases rs with
    | nil => simp at hr
    | cons r rs =>
      cases bs with
      | nil => simp at hb
      | cons b bs =>
        cases ps with
        | nil => simp at hp
        | cons p ps =>
          have hr' : i < rs.length := by simpa using hr
          have hb' : i < bs.length := by simpa using hb
          have hp' : i < ps.length := by simpa using hp
          simp only [assignedWeight, List.getElem_cons_succ, List.eraseIdx_cons_succ]
          rw [ih rs bs ps hr' hb' hp']
          ac_rfl

/-- Exact selected-coordinate tensor factor of the actual retained HB
chart. The pointwise normalized logarithm keeps its external scalar.
The remaining factor uses the original roles, blocks and tuple with
only the selected occurrence deleted. No convolution estimate yet. -/
theorem selected_log_tensor
    {S : Finset ℕ} {N j i : ℕ} {psi : ℝ → ℂ} {R z y A B : ℝ}
    {w : ℕ → ℂ} {bs : List Block}
    (hret : bs ∈ retained S N psi R z y w j)
    (hA : 1 < A) (hsel : firstMedium A B bs = some i) :
    ∃ (hi : i < bs.length) (hr : i < (roles j).length) (k : ℕ),
      bs[i] = .dyadic k ∧
      0 < Real.log (((2^(k+1) : ℕ) : ℝ)) ∧
      (∀ p : ℕ, (2^k : ℕ) < p → p ≤ 2^(k+1) →
        ‖((Real.log (p : ℝ) / Real.log (((2^(k+1) : ℕ) : ℝ))) : ℂ)‖ ≤ 1) ∧
      ∀ (n : ℕ) (ps : List ℕ) (_hps : ps ∈ factorTuples (2*(j+1)) n),
        ∃ hp : i < ps.length,
          ps.prod = n ∧
          assignedWeight z y (roles j) bs ps =
            blockValue z y (roles j)[i] bs[i] ps[i] *
              assignedWeight z y ((roles j).eraseIdx i) (bs.eraseIdx i) (ps.eraseIdx i) ∧
          ((roles j)[i] = .logarithm →
            assignedWeight z y (roles j) bs ps =
              (Real.log (((2^(k+1) : ℕ) : ℝ)) : ℂ) *
              ((if (2^k : ℕ) < ps[i] ∧ ps[i] ≤ 2^(k+1)
                then ((Real.log (ps[i] : ℝ) / Real.log (((2^(k+1) : ℕ) : ℝ))) : ℂ) *
                  roughOneSlot z ps[i] else 0) *
                assignedWeight z y ((roles j).eraseIdx i) (bs.eraseIdx i) (ps.eraseIdx i))) := by
  obtain ⟨hi,hr,k,hk,_,hlog,hprofile,hcoeff⟩ :=
    selected_log_normalization hret hA hsel
  refine ⟨hi,hr,k,hk,hlog,hprofile,?_⟩
  intro n ps hps
  have hs := factorTuples_spec (2*(j+1)) n ps hps
  have hp : i < ps.length := by
    rw [hs.1, ← roles_length j]
    exact hr
  have hsplit := assigned_split z y i (roles j) bs ps hr hi hp
  refine ⟨hp,hs.2.1,hsplit,?_⟩
  intro hrole
  rw [hsplit,hcoeff hrole ps[i],mul_assoc]

end
end ImbalancedChen.P5Z.ActualHBSelectedTensor
