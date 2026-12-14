import ImbalancedChen.F043V4WholeCellComputedTensor

/-!
F043.6.roles / F043.word.rev1: exact assembly on the original ALL16
source, after the literal computed W/selected partition has been bound
to each certified WholeCell. SOURCE CANDIDATE, not kernel accepted.
The genuine arithmetic complement is retained with its original weights.
No wall smallness, capacity licence, HB cutoff or asymptotic estimate is
asserted by this finite identity.
-/
namespace ImbalancedChen.P5Z.F043V4WholeCell
noncomputable section
open Classical Set
open scoped BigOperators
open ImbalancedChen ImbalancedChen.F043V4
open U1011OriginalSixteenArithmeticProducts
open OriginalOrdinaryPresievedSigma OriginalJointPresievedCompiler
open All16MarkedCommonFineSource All16MarkedCommonFineAssembly
open PresievedRoughGateMeshReserve All16FineMeshGateScalar
open All16MarkedFineScalarBudget ActualInnerMeshSeparatedGamma
open OriginalOrdinaryCommonBetaModel

/-- The literal computed tensor of one certified key; the residual rank
rather than the length of the full marked word determines the sign. -/
def computedTensorAtom (n N m r : ℕ) (eta : ℚ) (rho B A : ℝ)
    (k : Key n m r) (F : ℕ → ℝ) : ℝ :=
  let g := numericGroups n N m r eta A k
  (-1:ℝ)^r *
    ∑ e ∈ actualSmallRosserSupport N (cellCap n N eta k.1) ((N:ℝ)^rho),
      rawBetaWeight N (cellCap n N eta k.1) r ((N:ℝ)^rho) B e *
      (∑ a ∈ groupCarrier N (1/(m+1:ℝ)) g.1,
        ∑ b ∈ groupCarrier N (1/(m+1:ℝ)) g.2.1,
          ∑ d ∈ groupCarrier N (1/(m+1:ℝ)) g.2.2,
            groupGamma N (1/(m+1:ℝ)) g.1 a *
            groupGamma N (1/(m+1:ℝ)) g.2.1 b *
            groupGamma N (1/(m+1:ℝ)) g.2.2 d * F (e*(a*b*d)))

theorem certified_rawAtom_eq_computedTensorAtom {n N m r : ℕ}
    (hN : 1 ≤ N) {eta : ℚ} {rho B A : ℝ} {M : Set (ℝ × ℝ)}
    {k : Key n m r} (hk : k ∈ certifiedKeys n m r eta rho M)
    (F : ℕ → ℝ) :
    rawAtomLinear n N m r eta rho B k F =
      computedTensorAtom n N m r eta rho B A k F := by
  simpa only [computedTensorAtom] using
    (rawAtom_eq_computedTensor (B := B) (A := A) hN hk F)

/-- Original signed full-q source, not a newly chosen carrier.  Only the
certified atoms are regrouped; the exact complement is unchanged.
The parameter A is the original per-key group-program input, fixed before
any tuple or signed test; it is not a proved capacity bound. -/
theorem actual_all16_computed_tensor_plus_remainder_byKey (R n N m : ℕ)
    (hN : 1 < N) (eta : ℚ) (heta : 0 < eta)
    (rho B : ℝ) (M : Set (ℝ × ℝ)) (A : ∀ r, Key n m r → ℝ)
    (F : ℕ → ℝ) :
    (∑ q ∈ jointSupport n N eta ((N : ℝ) ^ rho)
      (U1011OriginalPairedRowPrimeTests.nativeMask M N),
      jointPresievedSigma n N eta ((N : ℝ) ^ rho) B
        (U1011OriginalPairedRowPrimeTests.nativeMask M N) q * F q) =
      (∑ r ∈ Finset.range (R + 1), ∑ k ∈ certifiedKeys n m r eta rho M,
        computedTensorAtom n N m r eta rho B (A r k) k F) +
      ∑ q ∈ remainderSupport R n N m eta rho M,
        remainderRho R n N m eta rho B M q * F q := by
  rw [actual_all16_common_fine_plus_remainder R n N m hN eta heta rho B M F]
  apply congrArg (fun x : ℝ => x +
    ∑ q ∈ remainderSupport R n N m eta rho M,
      remainderRho R n N m eta rho B M q * F q)
  apply Finset.sum_congr rfl
  intro r hr
  apply Finset.sum_congr rfl
  intro k hk
  exact certified_rawAtom_eq_computedTensorAtom (A := A r k) (le_of_lt hN) hk F

/-- Original signed full-q source, not a newly chosen carrier.  Only the
certified atoms are regrouped; the exact complement is unchanged.
The parameter A is the original group-program input, not a proved
capacity bound. -/
theorem actual_all16_computed_tensor_plus_remainder (R n N m : ℕ)
    (hN : 1 < N) (eta : ℚ) (heta : 0 < eta)
    (rho B A : ℝ) (M : Set (ℝ × ℝ)) (F : ℕ → ℝ) :
    (∑ q ∈ jointSupport n N eta ((N : ℝ) ^ rho)
      (U1011OriginalPairedRowPrimeTests.nativeMask M N),
      jointPresievedSigma n N eta ((N : ℝ) ^ rho) B
        (U1011OriginalPairedRowPrimeTests.nativeMask M N) q * F q) =
      (∑ r ∈ Finset.range (R + 1), ∑ k ∈ certifiedKeys n m r eta rho M,
        computedTensorAtom n N m r eta rho B A k F) +
      ∑ q ∈ remainderSupport R n N m eta rho M,
        remainderRho R n N m eta rho B M q * F q := by
  exact actual_all16_computed_tensor_plus_remainder_byKey R n N m hN eta heta
    rho B M (fun _ _ => A) F

/-- Original state sign multiplies both the certified atom family and
the genuine arithmetic complement.  No sign is absorbed into a new mask. -/
theorem actual_all16_signed_computed_source_byKey (R n N m : ℕ)
    (hN : 1 < N) (eta : ℚ) (heta : 0 < eta)
    (rho B epsilon : ℝ) (M : Set (ℝ × ℝ)) (A : ∀ r, Key n m r → ℝ)
    (F : ℕ → ℝ) :
    epsilon * (∑ q ∈ jointSupport n N eta ((N : ℝ) ^ rho)
      (U1011OriginalPairedRowPrimeTests.nativeMask M N),
      jointPresievedSigma n N eta ((N : ℝ) ^ rho) B
        (U1011OriginalPairedRowPrimeTests.nativeMask M N) q * F q) =
      (∑ r ∈ Finset.range (R + 1), ∑ k ∈ certifiedKeys n m r eta rho M,
        epsilon * computedTensorAtom n N m r eta rho B (A r k) k F) +
      epsilon * ∑ q ∈ remainderSupport R n N m eta rho M,
        remainderRho R n N m eta rho B M q * F q := by
  rw [actual_all16_computed_tensor_plus_remainder_byKey R n N m hN eta heta
    rho B M A F, mul_add]
  simp only [Finset.mul_sum]

#print axioms certified_rawAtom_eq_computedTensorAtom
#print axioms actual_all16_computed_tensor_plus_remainder_byKey
#print axioms actual_all16_computed_tensor_plus_remainder
#print axioms actual_all16_signed_computed_source_byKey
end
end ImbalancedChen.P5Z.F043V4WholeCell
