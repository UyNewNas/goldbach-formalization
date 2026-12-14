import ImbalancedChen.P5OriginalJointPresievedWallMassReceiver
import ImbalancedChen.TotientReciprocalBudget

/-!
F086 V4: remove the common-beta coordinate from the absolute wall mass.
SOURCE ONLY / UNCOMPILED. The actual remainder, physical long cutoff,
and nonzero coefficient are retained before projecting the (t,d) pairs.
No independent artificial e,d factorization or wall smallness is assumed.
-/
namespace ImbalancedChen.P5Z.OriginalJointPresievedLongTensor
noncomputable section
open Classical Set
open scoped BigOperators
open U1011OriginalSixteenArithmeticProducts P5U1011JointOverlap
open OriginalOrdinaryCommonBetaModel OriginalOrdinaryPresievedSigma
open OriginalJointPresievedCompiler OriginalJointCommonBetaModel
open OriginalCommonBetaActualParameters OriginalPresievedRoughRank
open All16PhysicalOwnerDiscrepancy All16ActualInnerWallReconstruction
open All16MarkedCommonFineAssembly

abbrev RoughWallMark := Four × ℕ

def roughWallMark (z : PairMark) : RoughWallMark := (z.1,z.2.2)

def activeLongRemainderPairs (R n N m Q : ℕ) (eta : ℚ)
    (rho B : ℝ) (M : Set (ℝ × ℝ)) : Finset PairMark :=
  (remainderPairs R n N m eta rho M).filter
    (fun z => Q < pairModulus z ∧
      pairWeight n N eta ((N : ℝ)^rho) B z ≠ 0)

def roughWallCarrier (R n N m Q : ℕ) (eta : ℚ)
    (rho B : ℝ) (M : Set (ℝ × ℝ)) : Finset RoughWallMark :=
  (activeLongRemainderPairs R n N m Q eta rho B M).image roughWallMark

def roughWallWeight (z : RoughWallMark) : ℝ :=
  1/(Nat.totient (fullPrefix z.1):ℝ) * (1/(Nat.totient z.2:ℝ))

def roughWallMass (R n N m Q : ℕ) (eta : ℚ)
    (rho B : ℝ) (M : Set (ℝ × ℝ)) : ℝ :=
  ∑ z ∈ roughWallCarrier R n N m Q eta rho B M, roughWallWeight z

theorem activePair_small_lt_level {n N : ℕ} {eta : ℚ} {w B : ℝ}
    {E : ℕ × ℕ → Prop} {z : PairMark}
    (hN : 1<N) (heta : 0<eta)
    (hz : z ∈ pairMarks n N eta w E)
    (hnz : pairWeight n N eta w B z ≠ 0) :
    0 < z.2.1 ∧ (z.2.1 : ℝ) < B := by
  obtain ⟨ht,hed⟩ := Finset.mem_sigma.mp hz
  obtain ⟨he,hd⟩ := Finset.mem_product.mp hed
  have hL := (U1011OriginalSixteenJointNearCapCompiler.compiled_legality hN heta ht).2.1
  have hepos : 0 < z.2.1 :=
    Nat.pos_of_ne_zero (actualSmallRosserSupport_squarefree _ _ _ he).ne_zero
  change rowCoefficient n N eta w B z.1 (z.2.1*z.2.2) ≠ 0 at hnz
  rw [rowCoefficient,presieved_coefficient_value hL he hd] at hnz
  have hb := (mul_ne_zero_iff.mp hnz).2
  unfold commonSmallWeight at hb
  split_ifs at hb with h
  · exact ⟨hepos,(actualSmallRosserPlus_active hb).2.1⟩
  · exact ⟨hepos,(actualSmallRosserMinus_active hb).2.1⟩

/-- Full physical totient splits only after both actual coprimality
statements are derived, including the distinct W branch. -/
theorem actual_pair_totient_factor {n N : ℕ} {eta : ℚ} {w : ℝ}
    {E : ℕ × ℕ → Prop} {z : PairMark}
    (hN : 1<N) (heta : 0<eta)
    (hz : z ∈ pairMarks n N eta w E)
    (hw : ∀ t ∈ U1011OriginalSixteenJointNearCapCompiler.ordinaryTuples n N E,
      w ≤ U1011OriginalSixteenJointNearCapCompiler.Z n N eta t) :
    1/(Nat.totient (pairModulus z):ℝ) =
      (1/(Nat.totient z.2.1:ℝ))*roughWallWeight (roughWallMark z) := by
  obtain ⟨ht,hed⟩ := Finset.mem_sigma.mp hz
  obtain ⟨he,hd⟩ := Finset.mem_product.mp hed
  have hj := pair_to_joint_mem hz
  have hr : z.2.1*z.2.2 ∈ rowSupport n N eta w z.1 :=
    (Finset.mem_sigma.mp hj).2
  have hcop := joint_row_coprime_prefix hN heta ht (hw z.1 ht) hr
  have hsmall := actualSmallRosserSupport_smallPrimeSupportedAt N _ w he
  have hrough := fixedRoughSupport_roughPrimeSupportedAt
    (ordinaryRetainOdd (U1011OriginalSixteenJointNearCapCompiler.D n N eta z.1))
      N _ w _ hd
  have hedCop := smallPrimeSupportedAt_coprime_roughPrimeSupportedAt hsmall hrough
  unfold pairModulus roughWallWeight roughWallMark
  rw [Nat.totient_mul hcop,Nat.totient_mul hedCop,Nat.cast_mul,Nat.cast_mul]
  ring

/-- The remainder coefficient on the unique physical fibre equals the
actual row coefficient. No absolute-value triangle loss occurs here. -/
theorem remainderRho_at_pair {R n N m : ℕ} {eta : ℚ} {rho B : ℝ}
    {M : Set (ℝ × ℝ)} {z : PairMark}
    (hN : 1<N) (heta : 0<eta)
    (hw : ∀ t ∈ U1011OriginalSixteenJointNearCapCompiler.ordinaryTuples n N
      (U1011OriginalPairedRowPrimeTests.nativeMask M N),
      (N:ℝ)^rho ≤ U1011OriginalSixteenJointNearCapCompiler.Z n N eta t)
    (hz : z ∈ remainderPairs R n N m eta rho M) :
    remainderRho R n N m eta rho B M (pairModulus z) =
      pairWeight n N eta ((N:ℝ)^rho) B z := by
  have hq : pairModulus z ∈ remainderSupport R n N m eta rho M :=
    Finset.mem_image_of_mem _ hz
  rw [remainderRho_eq_joint_on_support hN heta hw hq]
  exact jointSigma_eq_row (B := B) hN heta hw
    (pair_to_joint_mem (Finset.mem_filter.mp hz).1)

/-- Pull back the actual absolute physical mass, retaining the original
long cut and deleting only zero-weight original pairs. -/
theorem remainderAbsTotientMass_eq_activePairs {R n N m Q : ℕ}
    {eta : ℚ} {rho B : ℝ} {M : Set (ℝ × ℝ)}
    (hN : 1<N) (heta : 0<eta)
    (hw : ∀ t ∈ U1011OriginalSixteenJointNearCapCompiler.ordinaryTuples n N
      (U1011OriginalPairedRowPrimeTests.nativeMask M N),
      (N:ℝ)^rho ≤ U1011OriginalSixteenJointNearCapCompiler.Z n N eta t) :
    remainderAbsTotientMass R n N m Q eta rho B M =
      ∑ z ∈ activeLongRemainderPairs R n N m Q eta rho B M,
        |pairWeight n N eta ((N:ℝ)^rho) B z| /
          (Nat.totient (pairModulus z):ℝ) := by
  have hinj : Set.InjOn pairModulus
      (remainderPairs R n N m eta rho M : Set PairMark) := by
    intro x hx y hy h
    exact pair_modulus_injective hN heta _ hw
      (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 h
  unfold remainderAbsTotientMass activeLongRemainderPairs remainderSupport
  rw [Finset.sum_filter,Finset.sum_image hinj,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro z hz
  rw [remainderRho_at_pair hN heta hw hz]
  by_cases hQ : Q < pairModulus z <;>
    by_cases hzero : pairWeight n N eta ((N:ℝ)^rho) B z = 0 <;>
    simp [hQ,hzero]

/-- The (e,(t,d)) representation is injective even before the
arithmetic modulus uniqueness is used. -/
theorem pair_to_small_rough_injective :
    Function.Injective (fun z : PairMark => (z.2.1, roughWallMark z)) := by
  rintro ⟨t,e,d⟩ ⟨s,f,c⟩ h
  have he := congrArg Prod.fst h
  have ht := congrArg (fun z : ℕ × RoughWallMark => z.2.1) h
  have hd := congrArg (fun z : ℕ × RoughWallMark => z.2.2) h
  change e=f at he
  change t=s at ht
  change d=c at hd
  subst s
  subst f
  subst c
  rfl

/-- Remove the small beta coordinate using its true active level B.
The rough projected carrier is a set (each t,d is counted once).
The estimate is valid for every mesh m and cutoff Q, fixed or moving. -/
theorem remainderAbsTotientMass_le_small_budget {R n N m Q : ℕ}
    {eta : ℚ} {rho B : ℝ} {M : Set (ℝ × ℝ)}
    (hN : 1<N) (heta : 0<eta)
    (hw : ∀ t ∈ U1011OriginalSixteenJointNearCapCompiler.ordinaryTuples n N
      (U1011OriginalPairedRowPrimeTests.nativeMask M N),
      (N:ℝ)^rho ≤ U1011OriginalSixteenJointNearCapCompiler.Z n N eta t) :
    remainderAbsTotientMass R n N m Q eta rho B M ≤
      (4*(1+Real.log (max 1 (Nat.floor B:ℝ)))) *
        roughWallMass R n N m Q eta rho B M := by
  let S := activeLongRemainderPairs R n N m Q eta rho B M
  let T := roughWallCarrier R n N m Q eta rho B M
  let D := Nat.floor B
  let f : PairMark → ℕ × RoughWallMark := fun z => (z.2.1,roughWallMark z)
  let g : ℕ × RoughWallMark → ℝ :=
    fun x => (1/(Nat.totient x.1:ℝ))*roughWallWeight x.2
  have hsub : S.image f ⊆ (Finset.Icc 1 D).product T := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
    have hzR := (Finset.mem_filter.mp hz).1
    have hzP := (Finset.mem_filter.mp hzR).1
    have hnz := (Finset.mem_filter.mp hz).2.2
    have hsmall := activePair_small_lt_level hN heta hzP hnz
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr
      ⟨hsmall.1,Nat.le_floor hsmall.2.le⟩,Finset.mem_image_of_mem _ hz⟩
  have hg : ∀ x : ℕ × RoughWallMark, 0 ≤ g x := by
    intro x
    dsimp [g,roughWallWeight]
    positivity
  rw [remainderAbsTotientMass_eq_activePairs hN heta hw]
  change (∑ z ∈ S, |pairWeight n N eta ((N:ℝ)^rho) B z| /
      (Nat.totient (pairModulus z):ℝ)) ≤ _
  calc
    _ ≤ ∑ z ∈ S, g (f z) := by
      apply Finset.sum_le_sum
      intro z hz
      have hzP := (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1
      have hweight : |pairWeight n N eta ((N:ℝ)^rho) B z| ≤ 1 :=
        rowCoefficient_abs_le_one n N eta ((N:ℝ)^rho) B z.1 (z.2.1*z.2.2)
      calc
        _ ≤ 1/(Nat.totient (pairModulus z):ℝ) :=
          div_le_div_of_nonneg_right hweight (Nat.cast_nonneg _)
        _ = g (f z) := actual_pair_totient_factor hN heta hzP hw
    _ = ∑ x ∈ S.image f, g x :=
      (Finset.sum_image pair_to_small_rough_injective.injOn).symm
    _ ≤ ∑ x ∈ (Finset.Icc 1 D).product T, g x :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => hg x)
    _ = (∑ e ∈ Finset.Icc 1 D, 1/(Nat.totient e:ℝ)) *
        roughWallMass R n N m Q eta rho B M := by
      unfold roughWallMass
      change _ = _ * ∑ z ∈ T,roughWallWeight z
      rw [Finset.sum_product,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro e he
      rw [Finset.mul_sum]
      rfl
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right (sum_reciprocal_totient_le_log D)
      apply Finset.sum_nonneg
      intro z hz
      unfold roughWallWeight
      positivity

#print axioms actual_pair_totient_factor
#print axioms remainderAbsTotientMass_eq_activePairs
#print axioms remainderAbsTotientMass_le_small_budget

end
end ImbalancedChen.P5Z.OriginalJointPresievedLongTensor
