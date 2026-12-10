import ImbalancedChen.P3BActualTaggedHighConductorAbove
import Batteries.Tactic.OpenPrivate

/-! SOURCE_ONLY, uncompiled.
The exact owner-dependent signed physical modulus reindex needed by
the locked smoothing row estimate. Reuses the original active-pool
reindex without taking the triangle inequality before the signed sum.
No new analytic premise or change of the original cuts. -/
namespace ImbalancedChen.P3BActualTaggedSmoothRemainder
noncomputable section
open Classical Finset Part3 Part3.M001
open scoped BigOperators
open P3BActualMediumFamily P3BActualTaggedHighRank P3BActualTaggedGroupTensor
open P3BActualTaggedRegularMedium P3BActualTaggedRegularSum P3BActualTaggedUnitSlots
open P4AUpperTaggedParityCompiler («universe» label)
open P5Z.ActualCompactWeightedSlots P5Z.ActualComputedWLocalScale
open private high_cell_eq coefficient_eq_rank_sign label_length
  from ImbalancedChen.P3BActualTaggedHighRank
open private discrepancy_eq_nonprincipal_characters
  from ImbalancedChen.P3BActualTaggedConductorSplit

set_option maxHeartbeats 400000 in
theorem ownerHighAbove_zero_eq_signed_physical
    (D N cap : ℕ) (w z tau L ζ : ℝ)
    (d : MediumAtom) (keep : List ℕ → Bool) (tag : ℕ → List Bool)
    (hResidue : d.residue = (N : ℤ)) :
    let ρ := P4AUpperTaggedBetaAttachment.rho keep tag N cap w z tau L
    ∃ Q : Finset ℕ, Q ⊆ P4AUpperTaggedBetaAttachment.support N cap w z ∧
      (∀ r ∈ Q, 0 < r ∧ N.Coprime r ∧ ρ r ≠ 0 ∧ ‖(ρ r : ℂ)‖ ≤ 1) ∧
      (∑ key ∈ highCells keep tag N cap w z tau \
        physicalEligibleCells N cap w z tau L ζ d keep tag,
        highCellErrorAbove 0 D N cap w z tau L ζ tag key d) =
        ∑ r ∈ Q, (ρ r : ℂ) * d.discrepancy r := by
  classical
  intro ρ
  let A := actualSmallRosserSupport N cap w
  let U := «universe» N cap w z
  let C := highCells keep tag N cap w z tau \
    physicalEligibleCells N cap w z tau L ζ d keep tag
  let good (a q : ℕ) : Prop :=
    label tag N tau q ∈ C ∧
    (N : ℝ)^(21/100:ℝ) < (↑(a*q):ℝ) ∧
    (∀ j, ¬unitSlotLegal N ζ d j (a*q)) ∧ D < a*q ∧ ρ (a*q) ≠ 0
  let U' (a : ℕ) := U.filter (fun q => good a q)
  let T := (A ×ˢ U).filter (fun p => good p.1 p.2)
  let Q := T.image (fun p => p.1*p.2)
  let F (r : ℕ) := (ρ r : ℂ) * highDiscrepancy 0 N d r
  have hMul := smallRough_mul_injOn (small := A) (rough := U)
    (fun a ha => actualSmallRosserSupport_smallPrimeSupportedAt N cap w ha)
    (fun q hq => P2LowerFiniteCellRounding.universe_rough N cap w z hq)
  have hInj : Set.InjOn (fun p : ℕ × ℕ => p.1*p.2) (↑T : Set (ℕ × ℕ)) := by
    intro p hp p' hp' heq
    change p ∈ T at hp
    change p' ∈ T at hp'
    exact hMul (mem_filter.mp hp).1 (mem_filter.mp hp').1 heq
  have hSupport : Q ⊆ P4AUpperTaggedBetaAttachment.support N cap w z := by
    change Q ⊆ smallRoughModuli A U
    intro r hr
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hr
    exact mem_image.mpr ⟨p,(mem_filter.mp hp).1,rfl⟩
  have hFacts (r : ℕ) (hr : r ∈ Q) :
      0 < r ∧ N.Coprime r ∧ ρ r ≠ 0 ∧ ‖(ρ r : ℂ)‖ ≤ 1 := by
    have hs := hSupport hr
    obtain ⟨p,hp,hprod⟩ := mem_image.mp hr
    have hg : good p.1 p.2 := (mem_filter.mp hp).2
    have hρ : ρ r ≠ 0 := by
      rw [← hprod]
      exact hg.2.2.2.2
    refine ⟨Nat.pos_of_ne_zero
      (P4AUpperTaggedBetaAttachment.support_squarefree N cap w z hs).ne_zero,
      (P4AUpperTaggedBetaAttachment.support_coprime_target N cap w z hs).symm,
      hρ,?_⟩
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact P4AUpperTaggedBetaAttachment.rho_abs_le_one keep tag N cap w z tau L r
  have hNested :
      (∑ key ∈ C, highCellErrorAbove 0 D N cap w z tau L ζ tag key d) =
        ∑ a ∈ A, ∑ q ∈ U' a, F (a*q) := by
    unfold highCellErrorAbove
    change (∑ key ∈ C, ∑ a ∈ A, ∑ q ∈ U with label tag N tau q = key,
      signedSmall N cap w L (word key).length a *
        (if (N : ℝ)^(21/100:ℝ) < (↑(a*q):ℝ) ∧ ∀ j, ¬unitSlotLegal N ζ d j (a*q)
          then (if D < a*q then highDiscrepancy 0 N d (a*q) else 0) else 0)) = _
    rw [sum_comm]
    apply sum_congr rfl
    intro a ha
    calc
      _ = ∑ key ∈ C, ∑ q ∈ (U' a).filter (fun q => label tag N tau q = key),
          F (a*q) := by
        apply sum_congr rfl
        intro key hk
        simp only [U',filter_filter,sum_filter]
        apply sum_congr rfl
        intro q hq
        by_cases hkey : label tag N tau q = key
        · have hq' : q ∈ («universe» N cap w z).filter (fun q => label tag N tau q = key) :=
            mem_filter.mpr ⟨hq,hkey⟩
          rw [← high_cell_eq (mem_sdiff.mp hk).1] at hq'
          obtain ⟨hqU, _, hqc⟩ := mem_filter.mp (mem_filter.mp hq').1
          have hlen := label_length tag N tau q
          rw [hkey] at hlen
          have hρ := P4AUpperTaggedBetaAttachment.rho_at_product keep tag N cap w z tau L ha hqU
          rw [coefficient_eq_rank_sign hqU hqc, ← hlen] at hρ
          have he : signedSmall N cap w L (word key).length a = (ρ (a*q):ℂ) := by
            simp only [signedSmall,word,List.length_map,ρ,hρ,signAttachedCoefficient]
          by_cases hcut : (N : ℝ)^(21/100:ℝ) < (↑(a*q):ℝ) ∧
              ∀ j, ¬unitSlotLegal N ζ d j (a*q)
          · by_cases hD : D < a*q
            · by_cases hactive : ρ (a*q) ≠ 0
              · simp [good,hkey,hk,hcut.1,hcut.2,hD,hactive,he,F]
              · simp [good,hkey,hk,hcut.1,hcut.2,hD,hactive,he,F]
            · simp [good,hkey,hk,hcut.1,hcut.2,hD,he,F]
          · simp [good,hkey,hk,hcut,he,F]
        · simp [hkey]
      _ = _ := sum_fiberwise_of_maps_to
        (fun q hq => (mem_filter.mp hq).2.1) (fun q => F (a*q))
  have hPair : (∑ a ∈ A, ∑ q ∈ U' a, F (a*q)) =
      ∑ p ∈ T, F (p.1*p.2) := by
    simp only [T,U',sum_filter,sum_product]
  have hImage : (∑ p ∈ T, F (p.1*p.2)) = ∑ r ∈ Q, F r := by
    exact (sum_image hInj).symm
  refine ⟨Q,hSupport,hFacts,?_⟩
  change (∑ key ∈ C, highCellErrorAbove 0 D N cap w z tau L ζ tag key d) = _
  rw [hNested,hPair,hImage]
  apply sum_congr rfl
  intro r hr
  have hf := hFacts r hr
  have hD : highDiscrepancy 0 N d r = d.discrepancy r := by
    let _ : NeZero r := ⟨hf.1.ne'⟩
    rw [discrepancy_eq_nonprincipal_characters N d r hf.1 hf.2.1 hResidue]
    unfold highDiscrepancy
    congr 1
    apply congrArg (fun T : Finset (DirichletCharacter ℂ r) =>
      ∑ chi ∈ T, chi (N : ZMod r) * bdhAmplitude d.alphaCarrier d.alpha 1 r chi *
        bdhAmplitude d.betaCarrier d.beta 1 r chi)
    ext chi
    simp only [mem_filter]
    exact ⟨And.left, fun h => ⟨h,Nat.pos_of_ne_zero (DirichletCharacter.conductor_ne_zero chi)⟩⟩
  simp only [F,hD]

end
end ImbalancedChen.P3BActualTaggedSmoothRemainder

#print axioms ImbalancedChen.P3BActualTaggedSmoothRemainder.ownerHighAbove_zero_eq_signed_physical
