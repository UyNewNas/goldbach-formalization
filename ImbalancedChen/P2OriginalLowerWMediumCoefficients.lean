import ImbalancedChen.P2OriginalLowerWRoundedAttachedRegroup
import ImbalancedChen.P5OriginalStartsClassicalTail

/-!
The three actual W weights use the original target-coprime carrier. An
active attached group-three product is a small/rough product in the
same compiled common support.
-/

namespace ImbalancedChen.P2OriginalLowerWMediumCoefficients

noncomputable section

open scoped Classical
open P2LowerFiniteCellRounding («universe»)
open P2LowerFiniteCellBetaCompiler (support)
open P5OriginalStartsCommonBetaCount (commonCap commonPresieve)
open P5OriginalStartsClassicalTail (compiled_support_coprime_target)
open P2OriginalLowerWRoundedCarrierRegroup (carrierGroupCoefficient)
open P2OriginalLowerWRoundedAttachedRegroup (cellActiveSmall attachedThirdCoefficient)

/-- The same exact carrier mask gives the target-coprime condition of
either original rough-only group. -/
theorem carrier_group_nonzero_coprime_target (N cap : ℕ) (w z : ℝ)
    (T : Finset (List ℕ)) (rank : ℕ) {n : ℕ}
    (h : carrierGroupCoefficient N cap w z T rank n ≠ 0) : n.Coprime N := by
  have hn : n ∈ «universe» N cap w z := by
    by_contra hn
    exact h (by simp [carrierGroupCoefficient, hn])
  have hone : (1 : ℕ) ∈ actualSmallRosserSupport N cap w :=
    Nat.mem_divisors.mpr ⟨one_dvd _, actualSmallPrimeProduct_ne_zero N cap w⟩
  apply compiled_support_coprime_target N cap w z
  exact Finset.mem_image.mpr ⟨(1, n), Finset.mem_product.mpr ⟨hone, hn⟩, one_mul n⟩

/-- The third atom weight obeys the same target-coprime condition after
attachment of the original active small factors of this exact cell. -/
theorem attached_W_group_nonzero_coprime_target (retain : List ℕ → Bool) (N d : ℕ)
    (epsilon z tau : ℝ) (T : Finset (List ℕ)) (rank : ℕ) {n : ℕ} :
    let active := cellActiveSmall retain N epsilon z tau d
    let R := (T.image List.prod).filter
      (fun c => c ∈ «universe» N (commonCap N) (commonPresieve epsilon N) z)
    attachedThirdCoefficient active R T rank n ≠ 0 → n.Coprime N := by
  dsimp only
  intro hn
  let active := cellActiveSmall retain N epsilon z tau d
  let R := (T.image List.prod).filter
    (fun c => c ∈ «universe» N (commonCap N) (commonPresieve epsilon N) z)
  let pairs := (active.product R).filter (fun p : ℕ × ℕ => p.1 * p.2 = n)
  have hne : pairs.Nonempty := by
    by_contra hz
    have he : pairs = ∅ := Finset.not_nonempty_iff_eq_empty.mp hz
    apply hn
    change (∑ p ∈ pairs, actualNormalizedPrimeTupleCoefficient T rank p.2) = 0
    simp [he]
  obtain ⟨p, hp⟩ := hne
  obtain ⟨hp', hprod⟩ := Finset.mem_filter.mp hp
  obtain ⟨hs, hc⟩ := Finset.mem_product.mp hp'
  apply compiled_support_coprime_target N (commonCap N) (commonPresieve epsilon N) z
  exact Finset.mem_image.mpr ⟨p,
    Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hs).1, (Finset.mem_filter.mp hc).2⟩, hprod⟩

end

end ImbalancedChen.P2OriginalLowerWMediumCoefficients
