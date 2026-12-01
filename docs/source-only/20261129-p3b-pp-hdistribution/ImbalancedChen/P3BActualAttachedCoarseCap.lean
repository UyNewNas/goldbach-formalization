import ImbalancedChen.Part3ActualAttachedRoughFrontier
import ImbalancedChen.Part3PrimeProductChartTransfer

/-!
# Uniform support bound for the active compact attached coefficient

The original compact policy keeps its literal small factor and rough
frontier. The final rough product test bounds every higher visited rank
at the frozen third level, including the fallback outside the adopted cells.
-/

namespace ImbalancedChen.P3BActualAttachedCoarseCap

noncomputable section
open scoped BigOperators Classical
open Part3 Part3.ActualAttachedRoughFrontier

/-- The original modulus carrier with its zero coefficients removed. -/
def activeModuli (e h epsilon : ℝ) (m N : ℕ) (cap : ℕ → ℕ) : Finset ℕ :=
  (attachedUpperModuli 1 thirdPrefixRho epsilon
    (fun M => actualExtendedThirdCompactUpperPolicy e h m M false) cap N).filter
    (fun q => attachedUpperCoefficient 1 thirdPrefixRho epsilon
      (fun M => actualExtendedThirdCompactUpperPolicy e h m M false) cap N q ≠ 0)

private theorem compact_rawLevel_le_buffered_root
    (e h : ℝ) (m N : ℕ) (hN : 1 ≤ (N : ℝ)) (history : List ℕ) :
    actualExtendedThirdCompactRawLevel e h m N history ≤
      (N : ℝ) ^ (thirdPrefixTheta - 2 * e) := by
  by_cases hActive : actualExtendedThirdCompactActive e h m N history
  · obtain ⟨j, hj, hOwner⟩ := hActive
    rw [actualExtendedThirdCompactRawLevel_on_cell hj hOwner]
    apply Real.rpow_le_rpow_of_exponent_le hN
    exact thirdPrefixBufferedCap_le_root e (actualExtendedThirdPhysicalGamma e m j)
  · rw [actualExtendedThirdCompactRawLevel_inactive hActive]

/-- Every visited rough rank obeys the buffered root product cap. -/
theorem roughFrontier_prod_le_buffered_root
    (e h w : ℝ) (m N cap k : ℕ) (hN : 2 ≤ N) (he : e ≤ 1 / 384)
    (state : FirstExitDepthState ℕ)
    (hstate : state ∈ firstExitDepthFrontier k
      (actualExtendedThirdCompactUpperPolicy e h m N) (fun _ => 1) [] true 1
      (roughPrimeUniverse N cap w ((N : ℝ) ^ thirdPrefixRho))) :
    (state.selectedPrefix.prod : ℝ) ≤ (N : ℝ) ^ (thirdPrefixTheta - 2 * e) := by
  let carrier := roughPrimeUniverse N cap w ((N : ℝ) ^ thirdPrefixRho)
  have hNreal : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hNpos : (0 : ℝ) < N := zero_lt_one.trans_le hNreal
  have hlen := firstExitDepthFrontier_selected_length k
    (actualExtendedThirdCompactUpperPolicy e h m N) (fun _ => 1) [] carrier true 1
    (by simp) state hstate
  by_cases hk : 3 ≤ k
  · have hprime : ∀ p ∈ carrier, Nat.Prime p := fun _ hp => mem_roughPrimeUniverse_prime hp
    have hsort : (carrier.reverse ++ ([] : List ℕ)).Pairwise (· < ·) := by
      simpa only [carrier, List.append_nil, List.pairwise_reverse] using
        roughPrimeUniverse_pairwise_gt N cap w ((N : ℝ) ^ thirdPrefixRho)
    have hValid := mem_firstExitDepthFrontier_thirdCapped_valid
      (actualExtendedThirdCompactInitialPolicy e m N)
      (actualExtendedThirdCompactRawLevel e h m N) k (fun _ => 1) [] carrier true 1
      (by simp) rfl hprime hsort state hstate
    have hProd := (hValid.1 (by omega)).1
    exact hProd.le.trans (compact_rawLevel_le_buffered_root e h m N hNreal
      (rosserAncestor 3 state.selectedPrefix))
  · have hsub := mem_firstExitDepthFrontier_selected_reverse_sublist k
      (actualExtendedThirdCompactUpperPolicy e h m N) (fun _ => 1) carrier state hstate
    have hProd := List.prod_map_le_prod_map₀ (s := state.selectedPrefix.reverse)
      (fun p : ℕ => (p : ℝ)) (fun _ : ℕ => (N : ℝ) ^ thirdPrefixRho)
      (fun p _ => Nat.cast_nonneg p) (fun p hp => (mem_roughPrimeUniverse_upper (hsub.subset hp)).le)
    have hUpper : (state.selectedPrefix.prod : ℝ) ≤
        ((N : ℝ) ^ thirdPrefixRho) ^ state.selectedPrefix.length := by
      simpa only [List.map_const', List.prod_replicate, actualNatList_cast_prod,
        List.prod_reverse, List.length_reverse] using hProd
    have hz : 1 ≤ (N : ℝ) ^ thirdPrefixRho := Real.one_le_rpow hNreal (by norm_num [thirdPrefixRho])
    calc
      _ ≤ ((N : ℝ) ^ thirdPrefixRho) ^ (2 : ℕ) :=
        hUpper.trans (pow_le_pow_right₀ hz (show state.selectedPrefix.length ≤ 2 by omega))
      _ = (N : ℝ) ^ (2 * thirdPrefixRho) := by
        rw [pow_two, ← Real.rpow_add hNpos, two_mul]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hNreal (by
        change 2 * (19 / 96 : ℝ) ≤ 299 / 500 - 2 * e
        linarith only [he])

/-- The small attachment costs at most epsilon in the exponent. The root
buffer absorbs it before any signed medium estimate is used. -/
theorem attachedUpperCoefficient_nonzero_le_coarse_cap
    {e h epsilon : ℝ} {m N : ℕ} (cap : ℕ → ℕ)
    (hN : 2 ≤ N) (he₀ : 0 ≤ e) (he : e ≤ 1 / 384) (hepsilon : epsilon ≤ e)
    {q : ℕ} (hq : attachedUpperCoefficient 1 thirdPrefixRho epsilon
      (fun M => actualExtendedThirdCompactUpperPolicy e h m M false) cap N q ≠ 0) :
    (q : ℝ) ≤ (N : ℝ) ^ thirdPrefixTheta := by
  obtain ⟨a, k, state, _, ha, _, hstate, hq_prod, _, _⟩ :=
    actual_attached_upper_ne_zero_frontier e h epsilon m N cap hq
  have hb := roughFrontier_prod_le_buffered_root e h ((N : ℝ) ^ (epsilon ^ 2)) m N (cap N)
    k hN he state hstate
  have hNreal : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hNpos : (0 : ℝ) < N := zero_lt_one.trans_le hNreal
  calc
    (q : ℝ) = (a : ℝ) * (state.selectedPrefix.prod : ℝ) := by rw [hq_prod, Nat.cast_mul]
    _ ≤ (N : ℝ) ^ epsilon * (N : ℝ) ^ (thirdPrefixTheta - 2 * e) :=
      mul_le_mul ha.le hb (Nat.cast_nonneg _) (Real.rpow_nonneg hNpos.le _)
    _ = (N : ℝ) ^ (epsilon + (thirdPrefixTheta - 2 * e)) := (Real.rpow_add hNpos _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hNreal (by linarith only [he₀, hepsilon])

theorem activeModuli_geometry
    (e h epsilon : ℝ) (m N : ℕ) (cap : ℕ → ℕ)
    (hN : 2 ≤ N) (he₀ : 0 ≤ e) (he : e ≤ 1 / 384) (hepsilon : epsilon ≤ e)
    {q : ℕ} (hq : q ∈ activeModuli e h epsilon m N cap) :
    0 < q ∧ Squarefree q ∧ q.Coprime N ∧
      ‖(attachedUpperCoefficient 1 thirdPrefixRho epsilon
        (fun M => actualExtendedThirdCompactUpperPolicy e h m M false) cap N q : ℂ)‖ ≤ 1 ∧
      (q : ℝ) ≤ (N : ℝ) ^ thirdPrefixTheta := by
  unfold activeModuli at hq
  obtain ⟨hModulus, hNonzero⟩ := Finset.mem_filter.mp hq
  unfold attachedUpperModuli at hModulus
  have hSquarefree := actualSmallRoughModuli_squarefree _ _ _ _ _ hModulus
  have hCoprime := actualSmallRoughModuli_coprime_target _ _ _ _ _ hModulus
  refine ⟨Nat.pos_of_ne_zero hSquarefree.ne_zero, hSquarefree, hCoprime, ?_,
    attachedUpperCoefficient_nonzero_le_coarse_cap cap hN he₀ he hepsilon hNonzero⟩
  rw [Complex.norm_real, Real.norm_eq_abs]
  unfold attachedUpperCoefficient
  exact actualSmallRoughRho_abs_le_one _ _ _ _ _ _ _

/-- Removing zeros from the modulus sum preserves its exact signed kernel
and the original coefficient at every surviving modulus. -/
theorem finiteProductSignedError_eq_activeModuli
    (e h epsilon : ℝ) (m N a : ℕ) (cap : ℕ → ℕ) (B : Finset ℕ) (c : ℕ → ℂ) :
    let retain := fun M => actualExtendedThirdCompactUpperPolicy e h m M false
    let rho := attachedUpperCoefficient 1 thirdPrefixRho epsilon retain cap N
    finiteProductSignedError B (attachedUpperModuli 1 thirdPrefixRho epsilon retain cap N)
      a (fun q => (rho q : ℂ)) c =
    finiteProductSignedError B (activeModuli e h epsilon m N cap) a (fun q => (rho q : ℂ)) c := by
  intro retain rho
  unfold finiteProductSignedError activeModuli
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro q hq hNot
  have hzero : rho q = 0 := by
    by_contra hNonzero
    exact hNot (Finset.mem_filter.mpr ⟨hq, hNonzero⟩)
  change (rho q : ℂ) * _ = 0
  rw [hzero, Complex.ofReal_zero, zero_mul]

end
end ImbalancedChen.P3BActualAttachedCoarseCap
