import ImbalancedChen.P5OriginalJointPresievedLongTensor
import ImbalancedChen.P5JointPresievedSlotAffineRealization

/-!
F086 V4: eliminate rank truncation from the active ALL16 remainder.
SOURCE ONLY / UNCOMPILED / ZERO FORMAL CREDIT.
The actual nonzero joint coefficient fixes its unique pair (t,e,d).
The fixed rankBound is valid for this very pair, including W. Enlarging
the rank bank beyond this bound leaves the active remainder unchanged.
The remaining geometric failure is identified by a rejected WholeCell;
it is NOT asserted to have small arithmetic AP mass.
-/
namespace ImbalancedChen.P5Z.OriginalJointPresievedLongTensor

noncomputable section
open Classical Set
open scoped BigOperators
open U1011OriginalSixteenArithmeticProducts P5U1011JointOverlap
open OriginalOrdinaryPresievedSigma OriginalJointPresievedCompiler
open OriginalCommonBetaActualParameters OriginalJointCommonBetaModel
open OriginalPresievedRoughRank OriginalPresievedRoughPrimeSlots
open JointPresievedSlotAffineRealization
open All16PhysicalOwnerDiscrepancy All16ActualInnerWallReconstruction
open All16MarkedCommonFineSource All16MarkedFineScalarBudget
open All16MarkedCommonFineAssembly All16FineMeshGateScalar
open PresievedRoughGateMeshReserve

/-- The existential rank supplier is tied to the very same physical pair
by the original full-modulus injectivity. No ordinary15 premise enters. -/
theorem active_pair_rank_le {n N : ℕ} {eta : ℚ} {nu epsilon : ℝ}
    {E : ℕ × ℕ → Prop} {z : PairMark}
    (hN : 1 < N) (heta : 0 < eta) (hnu : 0 < nu) (he : 0 < epsilon)
    (heBudget : epsilon < epsilonBudget n eta nu)
    (hz : z ∈ pairMarks n N eta ((N : ℝ) ^ (nu * epsilon ^ 2)) E)
    (hnz : pairWeight n N eta ((N : ℝ) ^ (nu * epsilon ^ 2))
      ((N : ℝ) ^ (nu * epsilon)) z ≠ 0) :
    z.2.2.primeFactors.card ≤ rankBound nu epsilon := by
  have hw (t : Four) (ht : t ∈ U1011OriginalSixteenJointNearCapCompiler.ordinaryTuples n N E) :=
    (parameters_on_joint_row hN heta hnu he heBudget ht).1
  have hj := jointSigma_eq_row (B := (N : ℝ) ^ (nu * epsilon)) hN heta hw
    (pair_to_joint_mem hz)
  change jointPresievedSigma n N eta ((N : ℝ) ^ (nu * epsilon ^ 2))
    ((N : ℝ) ^ (nu * epsilon)) E (pairModulus z) =
    pairWeight n N eta ((N : ℝ) ^ (nu * epsilon ^ 2)) ((N : ℝ) ^ (nu * epsilon)) z at hj
  have hq : jointPresievedSigma n N eta ((N : ℝ) ^ (nu * epsilon ^ 2))
      ((N : ℝ) ^ (nu * epsilon)) E (pairModulus z) ≠ 0 := by rwa [hj]
  obtain ⟨t, ht, e, hes, d, hd, hqd, hrank, _, _⟩ :=
    actual_jointSigma_slot_affine_realization hN heta nu epsilon hnu he heBudget E hq
  let a : PairMark := ⟨t, (e,d)⟩
  have ha : a ∈ pairMarks n N eta ((N : ℝ) ^ (nu * epsilon ^ 2)) E :=
    Finset.mem_sigma.mpr ⟨ht, Finset.mem_product.mpr ⟨hes,hd⟩⟩
  have heq : z = a := pair_modulus_injective hN heta E hw hz ha hqd
  rw [heq]
  exact hrank

/-- For an actual active pair, every rank bank R >= rankBound has exactly
the same certified Cartesian membership as the rankBound bank. -/
theorem active_cartesian_rank_stable {R n N m : ℕ} {eta : ℚ}
    {nu epsilon : ℝ} {M : Set (ℝ × ℝ)} {z : PairMark}
    (hN : 1 < N) (heta : 0 < eta) (hnu : 0 < nu) (he : 0 < epsilon)
    (heBudget : epsilon < epsilonBudget n eta nu)
    (hR : rankBound nu epsilon ≤ R)
    (hz : z ∈ pairMarks n N eta ((N : ℝ) ^ (nu * epsilon ^ 2))
      (U1011OriginalPairedRowPrimeTests.nativeMask M N))
    (hnz : pairWeight n N eta ((N : ℝ) ^ (nu * epsilon ^ 2))
      ((N : ℝ) ^ (nu * epsilon)) z ≠ 0) :
    z ∈ cartesianPairs R n N m eta (nu * epsilon ^ 2) M ↔
      z ∈ cartesianPairs (rankBound nu epsilon) n N m eta (nu * epsilon ^ 2) M := by
  have hrank := active_pair_rank_le hN heta hnu he heBudget hz hnz
  constructor
  · intro h
    obtain ⟨r, hr, hk⟩ := Finset.mem_biUnion.mp h
    obtain ⟨k, hkey, hpair⟩ := Finset.mem_biUnion.mp hk
    have hcard := atom_pair_rank hN heta hkey hpair
    apply Finset.mem_biUnion.mpr
    refine ⟨r, Finset.mem_range.mpr (by omega), ?_⟩
    exact Finset.mem_biUnion.mpr ⟨k,hkey,hpair⟩
  · intro h
    obtain ⟨r, hr, hk⟩ := Finset.mem_biUnion.mp h
    have hr' := Finset.mem_range.mp hr
    exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_range.mpr (by omega), hk⟩

/-- Equality of actual remaining coefficients, not just a rank-count
upper bound: beyond the fixed rank, only zero-weight pairs can change. -/
theorem remainderRho_rank_stable {R n N m : ℕ} {eta : ℚ}
    {nu epsilon : ℝ} (M : Set (ℝ × ℝ)) (q : ℕ)
    (hN : 1 < N) (heta : 0 < eta) (hnu : 0 < nu) (he : 0 < epsilon)
    (heBudget : epsilon < epsilonBudget n eta nu)
    (hR : rankBound nu epsilon ≤ R) :
    remainderRho R n N m eta (nu * epsilon ^ 2) ((N : ℝ) ^ (nu * epsilon)) M q =
      remainderRho (rankBound nu epsilon) n N m eta (nu * epsilon ^ 2)
        ((N : ℝ) ^ (nu * epsilon)) M q := by
  unfold remainderRho remainderPairs
  simp only [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro z hz
  by_cases hzero : pairWeight n N eta ((N : ℝ) ^ (nu * epsilon ^ 2))
      ((N : ℝ) ^ (nu * epsilon)) z = 0
  · simp [hzero]
  · have hiff := active_cartesian_rank_stable hN heta hnu he heBudget hR hz hzero
    by_cases hc : z ∈ cartesianPairs R n N m eta (nu * epsilon ^ 2) M
    · have hc' := hiff.mp hc
      simp [hc,hc']
    · have hc' := fun h => hc (hiff.mpr h)
      simp [hc,hc']

/-- A pair actually represented by a certified cell with the original
marked and residual prime vectors is not in the arithmetic remainder.
The caller supplies membership in the literal alphabets, not an assumed
surrogate weight or geometric integral. -/
theorem actual_pair_covered_of_certified_key
    {R n N m r : ℕ} {eta : ℚ} {rho : ℝ} {M : Set (ℝ × ℝ)}
    {z : PairMark} {k : Key n m r} {u : Fin r → ℕ}
    (hr : r ≤ R) (hk : k ∈ certifiedKeys n m r eta rho M)
    (he : z.2.1 ∈ actualSmallRosserSupport N (cellCap n N eta k.1) ((N : ℝ) ^ rho))
    (hp : slots z.1 ∈ commonVectors N m 4 k.2.1)
    (hu : u ∈ commonVectors N m r k.2.2)
    (hprod : (List.ofFn u).prod = z.2.2) :
    z ∈ cartesianPairs R n N m eta rho M := by
  apply Finset.mem_biUnion.mpr
  refine ⟨r, Finset.mem_range.mpr (by omega), ?_⟩
  apply Finset.mem_biUnion.mpr
  refine ⟨k,hk,?_⟩
  apply Finset.mem_image.mpr
  refine ⟨(z.2.1, slots z.1, u), Finset.mem_product.mpr
    ⟨he, Finset.mem_product.mpr ⟨hp,hu⟩⟩, ?_⟩
  simp only [tuplePair, pack_slots, hprod] <;> cases z <;> rfl

/-- At sufficient rank, a nonzero remaining pair with its actual prime
vectors in a candidate fine key must fail at least one literal WholeCell
condition (provided the original w<=Z and owner-cap binding hold).
This is a geometric localization port, not an assertion of smallness. -/
theorem active_remainder_rejects_wholeCell
    {R n N m r : ℕ} {eta : ℚ} {nu epsilon : ℝ} {M : Set (ℝ × ℝ)}
    {z : PairMark} {k : Key n m r} {u : Fin r → ℕ}
    (hN : 1 < N) (heta : 0 < eta) (hnu : 0 < nu) (he : 0 < epsilon)
    (heBudget : epsilon < epsilonBudget n eta nu)
    (hR : rankBound nu epsilon ≤ R)
    (hz : z ∈ remainderPairs R n N m eta (nu * epsilon ^ 2) M)
    (hnz : pairWeight n N eta ((N : ℝ) ^ (nu * epsilon ^ 2))
      ((N : ℝ) ^ (nu * epsilon)) z ≠ 0)
    (hr : z.2.2.primeFactors.card = r)
    (hcut : nu * epsilon ^ 2 ≤ cellZeta n eta k.1)
    (hes : z.2.1 ∈ actualSmallRosserSupport N (cellCap n N eta k.1)
      ((N : ℝ) ^ (nu * epsilon ^ 2)))
    (hp : slots z.1 ∈ commonVectors N m 4 k.2.1)
    (hu : u ∈ commonVectors N m r k.2.2)
    (hprod : (List.ofFn u).prod = z.2.2) :
    ¬ WholeCell eta (nu * epsilon ^ 2) M k.1 k.2.1 k.2.2 := by
  intro hc
  have hpair := (Finset.mem_filter.mp hz).1
  have hrank := active_pair_rank_le hN heta hnu he heBudget hpair hnz
  have hrR : r ≤ R := by omega
  have hk : k ∈ certifiedKeys n m r eta (nu * epsilon ^ 2) M :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc, hcut⟩
  exact (Finset.mem_filter.mp hz).2
    (actual_pair_covered_of_certified_key hrR hk hes hp hu hprod)

#print axioms active_pair_rank_le
#print axioms active_cartesian_rank_stable
#print axioms remainderRho_rank_stable
#print axioms actual_pair_covered_of_certified_key
#print axioms active_remainder_rejects_wholeCell

end
end ImbalancedChen.P5Z.OriginalJointPresievedLongTensor
