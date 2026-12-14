import ImbalancedChen.F043V4FixedBetaMediumGates
import ImbalancedChen.P5ActualHBDyadicProductWindow
import ImbalancedChen.Part3DistributionTargets

/-!
F043.6.roles / F043.word.rev1. SOURCE CANDIDATE.
Use the original computed tensor coefficients, not a tuplewise
factorization. The dyadic owner is fixed for each integer modulus
factor, including the unit. Only occupied nonzero owner blocks need
capacity bounds. No actual HB alpha/beta or auxiliary SW is asserted.
-/
namespace ImbalancedChen.P5Z.F043V4MediumGammaOwners
noncomputable section
open scoped Classical BigOperators
open ImbalancedChen
open All16MarkedCommonFineSource All16MarkedFineScalarBudget
open All16ComputedWholeWordAssignment ActualInnerPerLabelGamma
open SameWholeAssignmentPerLabel F043V4AttachedGammaSupport
open F043V4WholeCellBetaCapacity U1011OriginalFifteenMediumNumericGates
open HBRightClosedDyadicRoles (Block Owns owner owner_owns owns_unique owner_mem_bank bank)
open ActualHBDyadicProductWindow (lower lower_pos owns_bounds)

theorem common_product_coprime (N m : ℕ) (J : List (Fin (m+1)))
    {q : ℕ} (hq : q ∈ support (commonAlphabet N m) J) :
    0 < q ∧ Nat.Coprime q N := by
  obtain ⟨ps,hps,rfl⟩ := Finset.mem_image.mp hq
  have hdata : ∀ p ∈ ps, Nat.Prime p ∧ ¬ p ∣ N :=
    actualPrimeSlotBox_forall (commonAlphabet N m) J _
      (fun i hi p hp => by
        have hh := mem_roughPrimeFinset.mp (Finset.mem_filter.mp hp).1
        exact ⟨hh.2.1,hh.2.2.1⟩) ps hps
  refine ⟨List.prod_pos (fun p hp => (hdata p hp).1.pos), ?_⟩
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [List.prod_cons,Nat.coprime_mul_iff_left]
    exact ⟨(hdata p (by simp)).1.coprime_iff_not_dvd.mpr (hdata p (by simp)).2,
      ih (fun a ha => hdata a (List.mem_cons_of_mem p ha))⟩

theorem common_attached_product_coprime (N cap m : ℕ)
    (J : List (Fin (m+1))) (w : ℝ) {q : ℕ}
    (hq : q ∈ attachedSupport (commonAlphabet N m) J N cap w) :
    0 < q ∧ Nat.Coprime q N := by
  obtain ⟨⟨e,d⟩,hed,rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨he,hd⟩ := Finset.mem_product.mp hed
  have hsmall := actualSmallRosserSupport_smallPrimeSupportedAt N cap w he
  obtain ⟨hd0,hdN⟩ := common_product_coprime N m J hd
  exact ⟨Nat.mul_pos (Nat.pos_of_ne_zero hsmall.1) hd0,
    Nat.coprime_mul_iff_left.mpr
      ⟨actualSmallRosserSupport_coprime_target N cap w he,hdN⟩⟩

/-- Literal zero extension outside both the arithmetic support and its
unique dyadic owner. This is not an absolute-value replacement. -/
def ownerCut (S : Finset ℕ) (f : ℕ → ℝ) (b : Block) (q : ℕ) : ℂ :=
  if q ∈ S ∧ Owns b q then (f q : ℂ) else 0

theorem ownerCut_nonzero {S : Finset ℕ} {f : ℕ → ℝ} {b : Block} {q : ℕ}
    (hq : ownerCut S f b q ≠ 0) : q ∈ S ∧ Owns b q ∧ f q ≠ 0 := by
  by_cases h : q ∈ S ∧ Owns b q
  · refine ⟨h.1,h.2,?_⟩
    intro hz
    exact hq (by simp [ownerCut,h,hz])
  · exact (hq (by simp [ownerCut,h])).elim

theorem ownerCut_carrier {S : Finset ℕ} {f : ℕ → ℝ} {b : Block} {q : ℕ}
    (hq : ownerCut S f b q ≠ 0) :
    q ∈ Part3.factorCarrier (lower b : ℝ) := by
  obtain ⟨_,ho,_⟩ := ownerCut_nonzero hq
  obtain ⟨hl,hu⟩ := owns_bounds ho
  have hlr : (lower b:ℝ) ≤ q := by exact_mod_cast hl
  have hur : (q:ℝ) ≤ 2*(lower b:ℝ) := by exact_mod_cast hu
  exact Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr hlr,
    (Nat.le_floor_iff (by positivity : 0 ≤ 2*(lower b:ℝ))).mpr hur⟩

theorem ownerCut_bound_and_coprime (N : ℕ) (S : Finset ℕ)
    (f : ℕ → ℝ) (b : Block)
    (hf : ∀ q, |f q| ≤ 1)
    (hc : ∀ q ∈ S, Nat.Coprime q N) (q : ℕ) :
    ‖ownerCut S f b q‖ ≤ 1 ∧
      (ownerCut S f b q ≠ 0 → Nat.Coprime q N) := by
  refine ⟨?_,fun h => hc q (ownerCut_nonzero h).1⟩
  by_cases h : q ∈ S ∧ Owns b q
  · simpa [ownerCut,h,Complex.norm_real] using hf q
  · simp [ownerCut,h]

/-- Nonzero blocks have a genuine arithmetic witness; use the lower
dyadic endpoint, not twice that endpoint, for the MediumAtom Q. -/
theorem occupied_owner_le_endpoint {S : Finset ℕ} {f : ℕ → ℝ}
    {b : Block} {H : ℝ}
    (h : ∃ q, ownerCut S f b q ≠ 0)
    (hbound : ∀ q, f q ≠ 0 → (q:ℝ) ≤ H) : (lower b:ℝ) ≤ H := by
  obtain ⟨q,hq⟩ := h
  obtain ⟨_,ho,hf⟩ := ownerCut_nonzero hq
  exact (show (lower b:ℝ) ≤ q by exact_mod_cast (owns_bounds ho).1).trans
    (hbound q hf)

theorem ownerCut_reconstruct (S : Finset ℕ) (f : ℕ → ℝ)
    {q L : ℕ} (hq : 0 < q) (hL : q ≤ L) :
    (∑ b ∈ bank L, ownerCut S f b q) = if q ∈ S then (f q:ℂ) else 0 := by
  rw [Finset.sum_eq_single (owner q)]
  · simp [ownerCut,owner_owns hq]
  · intro b hb hne
    have hn : ¬ Owns b q := fun h => hne (owns_unique hq h)
    simp [ownerCut,hn]
  · exact fun h => (h (owner_mem_bank hq hL)).elim

/-- Decreasing the three positive length parameters preserves the
actual four strict numeric gates; all exponents are nonnegative. -/
theorem numericGates_downward {N : ℕ} {x U a b c Q1 Q2 Q3 s : ℝ}
    (hU : 0 ≤ U) (h1 : 0 ≤ Q1) (h2 : 0 ≤ Q2) (h3 : 0 ≤ Q3)
    (ha : Q1 ≤ a) (hb : Q2 ≤ b) (hc : Q3 ≤ c)
    (h : NumericGates N x U a b c s) :
    NumericGates N x U Q1 Q2 Q3 s := by
  rcases h with ⟨j1,j2,j3,j4⟩
  refine ⟨ha.trans_lt j1,?_,?_,?_⟩
  · exact lt_of_le_of_lt (show U^2*Q2*Q3^2 ≤ U^2*b*c^2 by gcongr) j2
  · exact lt_of_le_of_lt (show (N:ℝ)^(7/32:ℝ)*U*Q1*Q2^5*Q3^2 ≤
      (N:ℝ)^(7/32:ℝ)*U*a*b^5*c^2 by gcongr) j3
  · exact lt_of_le_of_lt (show U^(23/16:ℝ)*Q1*Q2^(73/16:ℝ)*Q3^(39/16:ℝ) ≤
      U^(23/16:ℝ)*a*b^(73/16:ℝ)*c^(39/16:ℝ) by gcongr <;> norm_num) j4

#print axioms common_product_coprime
#print axioms common_attached_product_coprime
#print axioms ownerCut_nonzero
#print axioms ownerCut_carrier
#print axioms ownerCut_bound_and_coprime
#print axioms occupied_owner_le_endpoint
#print axioms ownerCut_reconstruct
#print axioms numericGates_downward
end
end ImbalancedChen.P5Z.F043V4MediumGammaOwners
