import ImbalancedChen.F043V4NativeRetainedBlocks
import ImbalancedChen.F043V4All16PhysicalZBound

/-!
F043.6.roles / F043.word.rev1. SOURCE CANDIDATE, not kernel accepted.
Exact finite all16 block functional on the original common-beta
coefficient, for arbitrary signed tests at the complete modulus.
Native mesh reconstruction only; not a byte restoration of the
missing historical twoFineOwner. No PP, collision or wall estimate.
-/
namespace ImbalancedChen.P5Z.F043V4NativeAll16BlockSum
noncomputable section
open scoped Classical BigOperators
open ImbalancedChen
open F043V4NativeRetainedBlocks F043V4NativeOwnerBlocks
open F043V4OwnerInterleavings F043V4RetainedRawRow
open OriginalOrdinaryCommonBetaModel OriginalOrdinaryPresievedSigma
open OriginalOrdinaryResidualArithmeticFactor OriginalPresievedRoughPrimeSlots
open OriginalJointPresievedCompiler U1011OriginalSixteenArithmeticProducts

def blockAtomLinear (N cap m : ℕ) (w Z L B : ℝ) (e : ℕ)
    (blocks : List (ℕ × ℕ)) (H : ℕ → ℝ) : ℝ :=
  (rankBeta N cap (actualPrimeLabelBlocksWord blocks).length w B e /
    (actualPrimeLabelBlocksFactorial blocks : ℝ)) *
      ∑ ps ∈ blockBox N cap m w Z blocks,
        (ArithmeticFunction.moebius ps.prod : ℝ) *
          (if retainedGate L ps.prod then H ps.prod else 0)

theorem retained_row_eq_block_scalar {N cap m e d : ℕ} {w Z L B : ℝ}
    (hL : 1 < L) (he : e ∈ actualSmallRosserSupport N cap w)
    (hd : d ∈ fixedRoughSupport (ordinaryRetainOdd L) N cap w Z)
    {blocks : List (ℕ × ℕ)} (hblocks : canonicalNativeBlocks N cap m w Z d = blocks) :
    presievedCoefficient N cap w Z L B (e * d) =
      rankBeta N cap (actualPrimeLabelBlocksWord blocks).length w B e *
        (ArithmeticFunction.moebius d : ℝ) := by
  have hlen : (actualPrimeLabelBlocksWord blocks).length = d.primeFactors.card := by
    rw [← hblocks, native_blocks_word]
    simp only [canonicalNativeWord, List.length_map, canonicalSlots_length hd]
  rw [presieved_coefficient_value hL he hd,
    retained_commonSmallWeight_eq_rankBeta hL hd,
    roughWeight_eq_moebius hL hd, hlen]
  ring

theorem block_atom_eq_active_product_sum {N cap m e : ℕ} {w Z L B : ℝ}
    (hN : 1 < N) (hZN : Z ≤ (N : ℝ))
    {blocks : List (ℕ × ℕ)} (hb : blocks ∈ blockKeys N cap m w Z L)
    (H : ℕ → ℝ) :
    blockAtomLinear N cap m w Z L B e blocks H =
      ∑ d ∈ blockActiveProducts N cap m w Z L blocks,
        rankBeta N cap (actualPrimeLabelBlocksWord blocks).length w B e *
          (ArithmeticFunction.moebius d : ℝ) * H d := by
  have hkey := block_key_word_order hN hZN hb
  have hdis : blocks.Pairwise (fun b c => Disjoint
      (ownerAlphabet N cap w Z (nativeOwner N cap m w Z) b.1)
      (ownerAlphabet N cap w Z (nativeOwner N cap m w Z) c.1)) := by
    have hs := actualPrimeFineLabelBlocksOfWord_order _ hkey.1
    rw [hkey.2] at hs
    apply hs.imp
    intro b c hbc
    apply Finset.disjoint_left.mpr
    intro p hp hq
    exact (Nat.ne_of_gt hbc)
      ((Finset.mem_filter.mp hp).2.symm.trans (Finset.mem_filter.mp hq).2)
  have hnorm := actualPrimeLabelBlocks_moebius_sum_disjoint
    (ownerAlphabet N cap w Z (nativeOwner N cap m w Z))
    blocks 1 (fun d => if retainedGate L d then H d else 0)
    (fun b hb p hp => (mem_roughPrimeFinset.mp (Finset.mem_filter.mp hp).1).2.1) hdis
  simp only [one_mul] at hnorm
  change (∑ ps ∈ blockBox N cap m w Z blocks,
      (ArithmeticFunction.moebius ps.prod : ℝ) *
        (if retainedGate L ps.prod then H ps.prod else 0)) /
      (actualPrimeLabelBlocksFactorial blocks : ℝ) =
    ∑ d ∈ blockProducts N cap m w Z blocks,
      (ArithmeticFunction.moebius d : ℝ) *
        (if retainedGate L d then H d else 0) at hnorm
  unfold blockAtomLinear
  calc
    _ = rankBeta N cap (actualPrimeLabelBlocksWord blocks).length w B e *
        ((∑ ps ∈ blockBox N cap m w Z blocks,
          (ArithmeticFunction.moebius ps.prod : ℝ) *
            (if retainedGate L ps.prod then H ps.prod else 0)) /
          (actualPrimeLabelBlocksFactorial blocks : ℝ)) := by ring
    _ = rankBeta N cap (actualPrimeLabelBlocksWord blocks).length w B e *
        ∑ d ∈ blockProducts N cap m w Z blocks,
          (ArithmeticFunction.moebius d : ℝ) *
            (if retainedGate L d then H d else 0) := by rw [hnorm]
    _ = _ := by
      rw [Finset.mul_sum]
      simp only [blockActiveProducts, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro d hd
      by_cases hsf : Squarefree d
      · by_cases hg : retainedGate L d <;> simp [hsf, hg, mul_assoc]
      · have hzero : ArithmeticFunction.moebius d = 0 :=
          ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf
        simp [hsf, hzero]

theorem block_atom_eq_retained_fibre {N cap m e : ℕ} {w Z L B : ℝ}
    (hN : 1 < N) (hZN : Z ≤ (N : ℝ)) (hL : 1 < L)
    (he : e ∈ actualSmallRosserSupport N cap w)
    {blocks : List (ℕ × ℕ)} (hb : blocks ∈ blockKeys N cap m w Z L)
    (H : ℕ → ℝ) :
    blockAtomLinear N cap m w Z L B e blocks H =
      ∑ d ∈ (fixedRoughSupport (ordinaryRetainOdd L) N cap w Z).filter
        (fun d => canonicalNativeBlocks N cap m w Z d = blocks),
          presievedCoefficient N cap w Z L B (e * d) * H d := by
  rw [block_atom_eq_active_product_sum hN hZN hb,
    ← retained_block_fibre_eq_active_products hN hZN hL hb]
  apply Finset.sum_congr rfl
  intro d hd
  obtain ⟨hd,hblocks⟩ := Finset.mem_filter.mp hd
  rw [retained_row_eq_block_scalar hL he hd hblocks]

theorem retained_row_sum_by_blocks {N cap m e : ℕ} {w Z L B : ℝ}
    (hN : 1 < N) (hZN : Z ≤ (N : ℝ)) (hL : 1 < L)
    (he : e ∈ actualSmallRosserSupport N cap w) (H : ℕ → ℝ) :
    (∑ d ∈ fixedRoughSupport (ordinaryRetainOdd L) N cap w Z,
      presievedCoefficient N cap w Z L B (e * d) * H d) =
      ∑ blocks ∈ blockKeys N cap m w Z L,
        blockAtomLinear N cap m w Z L B e blocks H := by
  have hf := Finset.sum_fiberwise_of_maps_to
    (s := fixedRoughSupport (ordinaryRetainOdd L) N cap w Z)
    (t := blockKeys N cap m w Z L) (g := canonicalNativeBlocks N cap m w Z)
    (fun d hd => Finset.mem_image_of_mem _ hd)
    (fun d => presievedCoefficient N cap w Z L B (e * d) * H d)
  rw [← hf]
  apply Finset.sum_congr rfl
  intro blocks hb
  exact (block_atom_eq_retained_fibre hN hZN hL he hb H).symm

def rowSmall (n N : ℕ) (eta : ℚ) (w : ℝ) (t : Four) : Finset ℕ :=
  actualSmallRosserSupport N
    (Nat.ceil (U1011OriginalSixteenJointNearCapCompiler.Z n N eta t)) w

def rowRough (n N : ℕ) (eta : ℚ) (w : ℝ) (t : Four) : Finset ℕ :=
  fixedRoughSupport
    (ordinaryRetainOdd (U1011OriginalSixteenJointNearCapCompiler.D n N eta t)) N
    (Nat.ceil (U1011OriginalSixteenJointNearCapCompiler.Z n N eta t)) w
    (U1011OriginalSixteenJointNearCapCompiler.Z n N eta t)

/-- The actual unique small/rough split is used at the complete modulus,
without an auxiliary owner or coefficient identity hypothesis. -/
theorem physical_row_pullback (n N : ℕ) (eta : ℚ) (w B : ℝ)
    (t : Four) (F : ℕ → ℝ) :
    (∑ r ∈ rowSupport n N eta w t,
      rowCoefficient n N eta w B t r * F (fullPrefix t * r)) =
      ∑ e ∈ rowSmall n N eta w t, ∑ d ∈ rowRough n N eta w t,
        rowCoefficient n N eta w B t (e * d) * F (fullPrefix t * (e * d)) := by
  have hpull := sum_smallRoughModuli
    (small := rowSmall n N eta w t) (rough := rowRough n N eta w t) (w := w)
    (fun e he => actualSmallRosserSupport_smallPrimeSupportedAt N
      (Nat.ceil (U1011OriginalSixteenJointNearCapCompiler.Z n N eta t)) w he)
    (fun d hd => fixedRoughSupport_roughPrimeSupportedAt
      (ordinaryRetainOdd (U1011OriginalSixteenJointNearCapCompiler.D n N eta t)) N
      (Nat.ceil (U1011OriginalSixteenJointNearCapCompiler.Z n N eta t)) w
      (U1011OriginalSixteenJointNearCapCompiler.Z n N eta t) hd)
    (fun r => rowCoefficient n N eta w B t r * F (fullPrefix t * r))
  simpa only [rowSupport, actualSmallRoughModuli, rowSmall, rowRough,
    smallRoughPairs, Finset.sum_product] using hpull

def all16BlockLinear (n N m : ℕ) (eta : ℚ) (w B : ℝ)
    (E : ℕ × ℕ → Prop) (F : ℕ → ℝ) : ℝ :=
  ∑ t ∈ U1011OriginalSixteenJointNearCapCompiler.ordinaryTuples n N E,
    ∑ e ∈ rowSmall n N eta w t,
      ∑ blocks ∈ blockKeys N
        (Nat.ceil (U1011OriginalSixteenJointNearCapCompiler.Z n N eta t)) m w
        (U1011OriginalSixteenJointNearCapCompiler.Z n N eta t)
        (U1011OriginalSixteenJointNearCapCompiler.D n N eta t),
        blockAtomLinear N
          (Nat.ceil (U1011OriginalSixteenJointNearCapCompiler.Z n N eta t)) m w
          (U1011OriginalSixteenJointNearCapCompiler.Z n N eta t)
          (U1011OriginalSixteenJointNearCapCompiler.D n N eta t) B e blocks
          (fun d => F (fullPrefix t * (e * d)))

theorem joint_linear_eq_sorted_blocks {n N : ℕ} (m : ℕ) {eta : ℚ} {w B : ℝ}
    (hN : 1 < N) (heta : 0 < eta) (E : ℕ × ℕ → Prop) (F : ℕ → ℝ) :
    (∑ q ∈ jointSupport n N eta w E,
      jointPresievedSigma n N eta w B E q * F q) =
        all16BlockLinear n N m eta w B E F := by
  rw [← joint_exact_pushforward n N eta w B E F]
  unfold all16BlockLinear
  apply Finset.sum_congr rfl
  intro t ht
  rw [physical_row_pullback]
  apply Finset.sum_congr rfl
  intro e he
  exact retained_row_sum_by_blocks hN
    (F043V4PhysicalCutoff.all16_physical_Z_le_N hN heta ht)
    (U1011OriginalSixteenJointNearCapCompiler.compiled_legality hN heta ht).2.1 he _

/-- Read the physical coefficient at each q independently of the later
signed test. This also covers points outside the displayed support. -/
def all16BlockSigma (n N m : ℕ) (eta : ℚ) (w B : ℝ)
    (E : ℕ × ℕ → Prop) (q : ℕ) : ℝ :=
  all16BlockLinear n N m eta w B E (fun x => if x = q then 1 else 0)

theorem all16_block_sigma_eq_joint {n N : ℕ} (m : ℕ)
    {eta : ℚ} {w B : ℝ} (hN : 1 < N) (heta : 0 < eta)
    (E : ℕ × ℕ → Prop) (q : ℕ) :
    all16BlockSigma n N m eta w B E q =
      jointPresievedSigma n N eta w B E q := by
  unfold all16BlockSigma
  rw [← joint_linear_eq_sorted_blocks m hN heta E]
  by_cases hq : q ∈ jointSupport n N eta w E
  · rw [Finset.sum_eq_single q]
    · simp
    · intro x hx hne
      simp [hne]
    · exact fun h => (h hq).elim
  · have hz : jointPresievedSigma n N eta w B E q = 0 := by
      unfold jointPresievedSigma
      apply Finset.sum_eq_zero
      intro a ha
      have hh := Finset.mem_filter.mp ha
      exact (hq (Finset.mem_image.mpr ⟨a,hh.1,hh.2⟩)).elim
    rw [hz]
    apply Finset.sum_eq_zero
    intro x hx
    have hne : x ≠ q := fun he => hq (he ▸ hx)
    simp [hne]

/-- Difference of any two signed arithmetic tests uses exactly the
same physical coefficient and the same sorted atoms. -/
theorem joint_difference_eq_sorted_blocks {n N : ℕ} (m : ℕ)
    {eta : ℚ} {w B : ℝ} (hN : 1 < N) (heta : 0 < eta)
    (E : ℕ × ℕ → Prop) (C M : ℕ → ℝ) :
    (∑ q ∈ jointSupport n N eta w E,
      jointPresievedSigma n N eta w B E q * (C q - M q)) =
      all16BlockLinear n N m eta w B E (fun q => C q - M q) :=
  joint_linear_eq_sorted_blocks m hN heta E _

#print axioms all16_block_sigma_eq_joint
#print axioms joint_difference_eq_sorted_blocks
#print axioms retained_row_eq_block_scalar
#print axioms block_atom_eq_active_product_sum
#print axioms block_atom_eq_retained_fibre
#print axioms retained_row_sum_by_blocks
#print axioms physical_row_pullback
#print axioms joint_linear_eq_sorted_blocks
end
end ImbalancedChen.P5Z.F043V4NativeAll16BlockSum
