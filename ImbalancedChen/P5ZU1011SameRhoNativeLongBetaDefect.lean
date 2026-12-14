import ImbalancedChen.P5ZU1011SameRhoNativeShortPPPaid
import ImbalancedChen.P5OriginalOrdinaryPresievedSigma

/-!
# F086: actual native long PP versus the ordinary common-beta comparator

SOURCE ONLY / UNCOMPILED / NOT ROOT ACCEPTED.

The historical F043 common-beta tensor is not the all-prime native sigma.
The comparator here is the actual ordinary (non-W) presieved coefficient.
The exact defect includes the W contribution, unmatched support and the
native residual-small versus common-small beta discrepancy. The union is
not claimed to satisfy the native physical cap. No estimate of the defect,
the comparator, or an artificial factorized coefficient is asserted.
-/

namespace ImbalancedChen.P5Z.U1011SameRhoNativePrimeCutoff

noncomputable section
open Classical
open scoped BigOperators
open U1011OriginalSixteenJointNearCapModulusConvolution
open OriginalOrdinaryCommonBetaModel OriginalOrdinaryResidualArithmeticFactor

/-- The actual ordinary comparator, with the SAME lower physical cutoff.
Its support is not assumed to be a subset of the native support. -/
def comparatorLongSupport (n N Q : ℕ) (eta : ℚ) (w : ℝ)
    (E : ℕ × ℕ → Prop) : Finset ℕ :=
  (OriginalOrdinaryPresievedSigma.physicalSupport n N eta w E).filter (fun q => Q < q)

def comparatorLongPP (n N Q : ℕ) (eta : ℚ) (w B : ℝ)
    (E : ℕ × ℕ → Prop) : ℝ :=
  Part3.primeProductSignedError 1 N N (comparatorLongSupport n N Q eta w E)
    (OriginalOrdinaryPresievedSigma.presievedSigma n N eta w B E)
    (P5S1SingletonPP.singletonWeight N (fun _ => 1))

def defectLongSupport (n N Q : ℕ) (eta : ℚ) (w : ℝ)
    (E : ℕ × ℕ → Prop) : Finset ℕ :=
  longSupport n N Q eta E ∪ comparatorLongSupport n N Q eta w E

/-- Both coefficients have their actual zero extensions. In particular,
the W row is not identified with the ordinary beta construction. -/
def nativeBetaDefect (n N : ℕ) (eta : ℚ) (w B : ℝ)
    (E : ℕ × ℕ → Prop) (q : ℕ) : ℝ :=
  sigma n N eta E q - OriginalOrdinaryPresievedSigma.presievedSigma n N eta w B E q

def defectLongPP (n N Q : ℕ) (eta : ℚ) (w B : ℝ)
    (E : ℕ × ℕ → Prop) : ℝ :=
  Part3.primeProductSignedError 1 N N (defectLongSupport n N Q eta w E)
    (nativeBetaDefect n N eta w B E) (P5S1SingletonPP.singletonWeight N (fun _ => 1))

theorem defectLongSupport_above_cutoff {n N Q : ℕ} {eta : ℚ} {w : ℝ}
    {E : ℕ × ℕ → Prop} {q : ℕ} (hq : q ∈ defectLongSupport n N Q eta w E) : Q < q := by
  rcases Finset.mem_union.mp hq with h | h
  · exact (Finset.mem_filter.mp h).2
  · exact (Finset.mem_filter.mp h).2

/-- For every signed test, the native sum equals comparator plus defect
on the actual union. The off-support contributions are paid by exact
zero extension, not a claim that the two physical supports coincide. -/
theorem nativeLong_eq_comparator_add_defect (n N Q : ℕ) (eta : ℚ) (w B : ℝ)
    (E : ℕ × ℕ → Prop) (F : ℕ → ℝ) :
    (∑ q ∈ longSupport n N Q eta E, sigma n N eta E q * F q) =
      (∑ q ∈ comparatorLongSupport n N Q eta w E,
        OriginalOrdinaryPresievedSigma.presievedSigma n N eta w B E q * F q) +
      ∑ q ∈ defectLongSupport n N Q eta w E, nativeBetaDefect n N eta w B E q * F q := by
  have hn : (∑ q ∈ longSupport n N Q eta E, sigma n N eta E q * F q) =
      ∑ q ∈ defectLongSupport n N Q eta w E, sigma n N eta E q * F q := by
    apply Finset.sum_subset
    · intro q hq
      exact Finset.mem_union.mpr (Or.inl hq)
    · intro q hq hnot
      have hc := defectLongSupport_above_cutoff hq
      have hoff : q ∉ modulusSupport n N eta E := by
        intro h
        exact hnot (Finset.mem_filter.mpr ⟨h,hc⟩)
      rw [sigma_zero_off_support hoff, zero_mul]
  have hp : (∑ q ∈ comparatorLongSupport n N Q eta w E,
        OriginalOrdinaryPresievedSigma.presievedSigma n N eta w B E q * F q) =
      ∑ q ∈ defectLongSupport n N Q eta w E,
        OriginalOrdinaryPresievedSigma.presievedSigma n N eta w B E q * F q := by
    apply Finset.sum_subset
    · intro q hq
      exact Finset.mem_union.mpr (Or.inr hq)
    · intro q hq hnot
      have hc := defectLongSupport_above_cutoff hq
      have hoff : q ∉ OriginalOrdinaryPresievedSigma.physicalSupport n N eta w E := by
        intro h
        exact hnot (Finset.mem_filter.mpr ⟨h,hc⟩)
      rw [OriginalOrdinaryPresievedSigma.presievedSigma_eq_zero_off_support n N eta w B E hoff,
        zero_mul]
  rw [hn, hp, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q hq
  unfold nativeBetaDefect
  ring

theorem longPP_eq_comparator_add_defect (n N Q : ℕ) (eta : ℚ) (w B : ℝ)
    (E : ℕ × ℕ → Prop) :
    longPP n N Q eta E =
      comparatorLongPP n N Q eta w B E + defectLongPP n N Q eta w B E := by
  unfold longPP comparatorLongPP defectLongPP
  simp only [P5S1SingletonPP.primeProductSignedError_singleton_eq]
  exact nativeLong_eq_comparator_add_defect n N Q eta w B E
    (fun q => finitePrimitiveDiscrepancy (chenPrimePrefix N) (fun _ => 1) N q)

/-- Actual pointwise defect on a matched ordinary mark: the historical
rough residual and the common beta still use their own literal weights.
No assertion of equality of these two small-prime coefficients is made. -/
theorem nativeBetaDefect_on_ordinary_product {n N e d : ℕ} {eta : ℚ} {w B : ℝ}
    {E : ℕ × ℕ → Prop} {t : U1011OriginalSixteenArithmeticProducts.Four}
    (hN : 1 < N) (heta : 0 < eta)
    (hw : ∀ s ∈ OriginalOrdinaryPresievedSigma.tuples n N E,
      w ≤ U1011OriginalSixteenJointNearCapCompiler.Z n N eta s)
    (ht : t ∈ OriginalOrdinaryPresievedSigma.tuples n N E)
    (he : e ∈ actualSmallRosserSupport N
      (Nat.ceil (U1011OriginalSixteenJointNearCapCompiler.Z n N eta t)) w)
    (hd : d ∈ fixedRoughSupport
      (ordinaryRetainOdd (U1011OriginalSixteenJointNearCapCompiler.D n N eta t)) N
      (Nat.ceil (U1011OriginalSixteenJointNearCapCompiler.Z n N eta t)) w
      (U1011OriginalSixteenJointNearCapCompiler.Z n N eta t)) :
    nativeBetaDefect n N eta w B E
        (U1011OriginalSixteenArithmeticProducts.fullPrefix t * (e*d)) =
      roughWeight N (Nat.ceil (U1011OriginalSixteenJointNearCapCompiler.Z n N eta t))
        w (U1011OriginalSixteenJointNearCapCompiler.Z n N eta t)
        (U1011OriginalSixteenJointNearCapCompiler.D n N eta t) d *
      (residualSmallWeight N (Nat.ceil (U1011OriginalSixteenJointNearCapCompiler.Z n N eta t))
        w (U1011OriginalSixteenJointNearCapCompiler.D n N eta t) d e -
       commonSmallWeight N (Nat.ceil (U1011OriginalSixteenJointNearCapCompiler.Z n N eta t))
        w (U1011OriginalSixteenJointNearCapCompiler.Z n N eta t)
        (U1011OriginalSixteenJointNearCapCompiler.D n N eta t) B d e) := by
  have ht' := (Finset.mem_filter.mp ht).1
  have hp := (Finset.mem_filter.mp ht).2
  have hL := (U1011OriginalSixteenJointNearCapCompiler.compiled_legality hN heta ht').2.1
  have hm : (⟨t,e*d⟩ : OriginalOrdinaryPresievedSigma.Mark) ∈
      OriginalOrdinaryPresievedSigma.marks n N eta w E := by
    apply Finset.mem_sigma.mpr
    refine ⟨ht, ?_⟩
    exact Finset.mem_image.mpr ⟨(e,d), Finset.mem_product.mpr ⟨he,hd⟩, rfl⟩
  have hpr := OriginalOrdinaryPresievedSigma.presievedSigma_eq_row (B := B) hN heta hw hm
  change OriginalOrdinaryPresievedSigma.presievedSigma n N eta w B E
      (U1011OriginalSixteenArithmeticProducts.fullPrefix t*(e*d)) =
      presievedCoefficient N (Nat.ceil (U1011OriginalSixteenJointNearCapCompiler.Z n N eta t))
        w (U1011OriginalSixteenJointNearCapCompiler.Z n N eta t)
        (U1011OriginalSixteenJointNearCapCompiler.D n N eta t) B (e*d) at hpr
  unfold nativeBetaDefect
  rw [hpr]
  exact ordinary_same_sigma_presieved_difference hN heta ht' hp (hw t ht) hL he hd

#print axioms nativeLong_eq_comparator_add_defect
#print axioms longPP_eq_comparator_add_defect
#print axioms nativeBetaDefect_on_ordinary_product

end
end ImbalancedChen.P5Z.U1011SameRhoNativePrimeCutoff
