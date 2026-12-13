import ImbalancedChen.P5OriginalPresievedRoughPrimeSlots
import ImbalancedChen.F043V4PhysicalRoles
import Mathlib.Data.List.OfFn

/-! F043.6.roles: actual ALL16 prefix plus canonical residual slots.
This uses the native row's own Z and D. The imported native source is
historically source-only, so this is a candidate, not an accepted
supplier. No generic precedence relation or free marked factor is
inserted. Fine-label and actual beta-weight binding remain separate. -/
namespace ImbalancedChen.P5Z.F043V4All16Roles
noncomputable section
open Classical
open scoped BigOperators
open U1011OriginalSixteenArithmeticProducts P5U1011JointOverlap
open OriginalOrdinaryCommonBetaModel OriginalOrdinaryResidualArithmeticFactor
open OriginalPresievedRoughPrimeSlots
open MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser

def nativeWord (n N : ℕ) (eta : ℚ) (w : ℝ) (t : Four) (d : ℕ) : List ℕ :=
  List.ofFn (slots t) ++ rowSlots n N eta w t d

/-- ALL16 uses the four original marked occurrences first, followed
by the original strictly descending rough residual. The cross-role
precedence follows from the actual row cutoff, not a label heuristic.
This includes the W policy because ordinaryTuples is the joint carrier. -/
theorem nativeWord_strictOrder {n N d : ℕ} {eta : ℚ} {w : ℝ}
    {E : ℕ × ℕ → Prop} {t : Four} (hN : 1<N) (heta : 0<eta)
    (ht : t ∈ U1011OriginalSixteenJointNearCapCompiler.ordinaryTuples n N E) :
    (nativeWord n N eta w t d).Pairwise (· > ·) := by
  have ht' : t ∈ jointSelector N E := (Finset.mem_filter.mp ht).1
  have hanti := slots_strictAnti ht'
  have hZ := (U1011OriginalSixteenJointNearCapCompiler.compiled_legality hN heta ht).2.2.1
  unfold nativeWord
  apply List.pairwise_append.mpr
  refine ⟨List.pairwise_ofFn.mpr hanti, canonicalSlots_descending _ _ _ _ _, ?_⟩
  intro p hp q hq
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
  have hq' := (canonicalSlots_prime_data hq).2.2.2
  have hleast : ((slots t 3):ℝ) ≤ (slots t i:ℝ) := by
    exact_mod_cast hanti.antitone (show i≤(3:Fin 4) by omega)
  have hZ' : U1011OriginalSixteenJointNearCapCompiler.Z n N eta t ≤
      (slots t 3:ℝ) := by simpa [slots] using hZ
  exact_mod_cast hq'.trans_le (hZ'.trans hleast)

theorem nativeWord_prime {n N d : ℕ} {eta : ℚ} {w : ℝ}
    {E : ℕ × ℕ → Prop} {t : Four}
    (ht : t ∈ U1011OriginalSixteenJointNearCapCompiler.ordinaryTuples n N E) :
    ∀ p ∈ nativeWord n N eta w t d, Nat.Prime p := by
  intro p hp
  rw [nativeWord,List.mem_append] at hp
  rcases hp with hp|hp
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
    exact slots_prime (Finset.mem_filter.mp ht).1 i
  · exact (canonicalSlots_prime_data hp).1

/-- Retain the full physical product and residual parity separately.
In particular no parity of the marked prefix or replacement by a
residual quotient is used to compute the original rough sign. -/
theorem nativeWord_product_sign {n N d : ℕ} {eta : ℚ} {w : ℝ}
    {E : ℕ × ℕ → Prop} {t : Four} (hN : 1<N) (heta : 0<eta)
    (ht : t ∈ U1011OriginalSixteenJointNearCapCompiler.ordinaryTuples n N E)
    (hd : d ∈ fixedRoughSupport
      (ordinaryRetainOdd (U1011OriginalSixteenJointNearCapCompiler.D n N eta t)) N
      (Nat.ceil (U1011OriginalSixteenJointNearCapCompiler.Z n N eta t))
      w (U1011OriginalSixteenJointNearCapCompiler.Z n N eta t)) :
    (nativeWord n N eta w t d).prod = fullPrefix t*d ∧
    (nativeWord n N eta w t d).length = 4+d.primeFactors.card ∧
    roughWeight N (Nat.ceil (U1011OriginalSixteenJointNearCapCompiler.Z n N eta t))
      w (U1011OriginalSixteenJointNearCapCompiler.Z n N eta t)
      (U1011OriginalSixteenJointNearCapCompiler.D n N eta t) d =
        (-1:ℝ)^(rowSlots n N eta w t d).length := by
  have hL := (U1011OriginalSixteenJointNearCapCompiler.compiled_legality hN heta ht).2.1
  refine ⟨?_,?_,roughWeight_eq_slot_sign hL hd⟩
  · rw [nativeWord,List.prod_append,List.prod_ofFn,rowSlots,canonicalSlots_prod hd]
    rfl
  · rw [nativeWord,List.length_append,List.length_ofFn,rowSlots,canonicalSlots_length hd]

/-- The actual row coefficient uses the residual parity and the original
common beta attachment, evaluated at the original physical row.
The sign test selecting beta is not recomputed from the full word. -/
theorem nativeWord_rowCoefficient {n N e d : ℕ} {eta : ℚ} {w B : ℝ}
    {E : ℕ × ℕ → Prop} {t : Four} (hN : 1<N) (heta : 0<eta)
    (ht : t ∈ U1011OriginalSixteenJointNearCapCompiler.ordinaryTuples n N E)
    (he : e ∈ actualSmallRosserSupport N
      (Nat.ceil (U1011OriginalSixteenJointNearCapCompiler.Z n N eta t)) w)
    (hd : d ∈ fixedRoughSupport
      (ordinaryRetainOdd (U1011OriginalSixteenJointNearCapCompiler.D n N eta t)) N
      (Nat.ceil (U1011OriginalSixteenJointNearCapCompiler.Z n N eta t))
      w (U1011OriginalSixteenJointNearCapCompiler.Z n N eta t)) :
    OriginalOrdinaryPresievedSigma.rowCoefficient n N eta w B t (e*d) =
      (-1:ℝ)^(rowSlots n N eta w t d).length *
        commonSmallWeight N
          (Nat.ceil (U1011OriginalSixteenJointNearCapCompiler.Z n N eta t))
          w (U1011OriginalSixteenJointNearCapCompiler.Z n N eta t)
          (U1011OriginalSixteenJointNearCapCompiler.D n N eta t) B d e := by
  have hL := (U1011OriginalSixteenJointNearCapCompiler.compiled_legality hN heta ht).2.1
  rw [OriginalOrdinaryPresievedSigma.rowCoefficient,
    presieved_coefficient_value hL he hd]
  rw [roughWeight_eq_slot_sign hL hd]

#print axioms nativeWord_rowCoefficient
#print axioms nativeWord_strictOrder
#print axioms nativeWord_prime
#print axioms nativeWord_product_sign
end
end ImbalancedChen.P5Z.F043V4All16Roles
