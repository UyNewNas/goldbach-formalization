import ImbalancedChen.P3BActualTaggedRegularSum
import ImbalancedChen.Part3ActualCompactAllRankSupport

namespace ImbalancedChen.P3BActualTaggedRegularSum
noncomputable section
open Classical Finset
open P4AUpperTaggedParityCompiler P3BActualTaggedHighRank

/-- The original raw witness is a decreasing physical prime word with full
square gates, whenever the actual keep policy supplies its ordinary guard.
The guard is an explicit consumer obligation, not an analytic assumption. -/
theorem rawSupport_full_square_witness (N cap : ℕ) (w z R : ℝ)
    (keep : List ℕ → Bool) (hR : 1 < R)
    (hguard : ∀ pre, keep pre = true → ordinaryRosserPrefixAdmissible false R pre)
    {d : ℕ} (hd : d ∈ rawSupport keep N cap w z) :
    ∃ ps : List ℕ, ps.prod = d ∧ ps.Sublist (roughPrimeUniverse N cap w z) ∧
      actualDwellSupport R ps := by
  let P := oddFirstExitPolicy keep
  change d ∈ fixedRoughSupport (P false) N cap w z at hd
  rw [UpperPolicyFiniteBridge.fixedRoughSupport_eq_firstExitRetainedModuli_of_even_retained
    P (oddFirstExitPolicy_even _) N cap w z] at hd
  obtain ⟨ps,hsub,hvalid,hprod⟩ := (mem_firstExitRetainedModuli_iff_validSelection P _ d).mp hd
  have hp (p : ℕ) (h : p ∈ ps) : p.Prime := mem_roughPrimeUniverse_prime (hsub.subset h)
  have hs := (roughPrimeUniverse_pairwise_gt N cap w z).sublist hsub
  have hdom : ∀ positive pre, P positive pre = true → ordinaryParityRosserPolicy false R positive pre = true := by
    intro positive pre h
    cases positive with
    | true => exact ordinaryParityRosserPolicy_upper_even _ _
    | false =>
      have hk : keep pre = true := by simpa only [P,oddFirstExitPolicy,Bool.false_or] using h
      simpa only [ordinaryParityRosserPolicy,Bool.false_eq_true,if_false,oddFirstExitPolicy,
        Bool.false_or,decide_eq_true_eq] using hguard pre hk
  have lift (pre : List ℕ) (positive : Bool) (chosen : List ℕ)
      (hv : FirstExitValidSelection P pre positive chosen) :
      FirstExitValidSelection (ordinaryParityRosserPolicy false R) pre positive chosen := by
    induction chosen generalizing pre positive with
    | nil => trivial
    | cons n ns ih => exact ⟨hdom _ _ hv.1, ih _ _ hv.2⟩
  have hv := lift [] true ps hvalid
  have hroot : d ∈ firstExitRetainedModuli (ordinaryParityRosserPolicy false R)
      (roughPrimeUniverse N cap w z) :=
    (mem_firstExitRetainedModuli_iff_validSelection _ _ d).mpr ⟨ps,hsub,hv,hprod⟩
  have hprime (p : ℕ) (h : p ∈ roughPrimeUniverse N cap w z) : p.Prime :=
    mem_roughPrimeUniverse_prime h
  rw [ordinaryParityRosserRetainedModuli_eq false R hR _
    (roughPrimeUniverse_pairwise_gt N cap w z) hprime (by simp)] at hroot
  have hfull := (mem_ordinaryRosserRetainedModuli_iff false R hR _
    (roughPrimeUniverse_pairwise_gt N cap w z) hprime d).mp hroot
  have hset : ps.toFinset = d.primeFactors := by
    change ps.toFinset = d.primeFactorsList.toFinset
    ext p; simp only [List.mem_toFinset]; exact (Nat.primeFactorsList_unique hprod hp).mem_iff
  refine ⟨ps,hprod,hsub, Part3.ActualCompactAllRankSupport.upper_set_dwell_support ps hp hs ?_⟩
  rw [hset]
  simpa only [Bool.false_eq_true,if_false] using hfull.2.2

end
end ImbalancedChen.P3BActualTaggedRegularSum
