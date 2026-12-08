import ImbalancedChen.Part3OriginalPeterssonPretrace
import ImbalancedChen.Part3NativePeriod64Reconstruction
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! The actual printed holomorphic coefficient at the manuscript cusp-one
matrix, as a complex-linear functional on the native Petersson space.
The positive-frequency S03 packet uses the same finite coefficients and
the literal original dephasing. No free row-identification hypothesis is
used. The original ABL coefficient relation remains explicit below. -/
namespace ImbalancedChen.Part3.ActualHolomorphicPacket20261209

noncomputable section
open Complex Finset
open scoped BigOperators MatrixGroups
open OriginalHolomorphicPeterssonSpace20261112 (Forms)
open scoped OriginalHolomorphicPeterssonSpace20261112
open OriginalHolomorphicCuspFrames20261110 (sieveCoeff)
open OriginalPeterssonPretrace20261112 (raw)
open Gamma0ActualCuspsSourceOnly (cuspOneMatrix)

/-- The printed coefficient is the literal factorial normalization times
the native `sieveCoeff`. Using the raw q-coefficient keeps this map valid
also at frequency zero; no positivity premise is needed for linearity. -/
def printedCoeffMap (N j : ℕ) [NeZero N] (n : ℕ) :
    Forms N (j + 1) →ₗ[ℂ] ℂ :=
  (Real.sqrt (((2 * j + 1).factorial : ℝ) /
      (4 * Real.pi) ^ (2 * j + 1)) : ℂ) •
    ((((n : ℝ) ^ (-(2 * ((j + 1 : ℕ) : ℝ) - 1) / 2) : ℝ) : ℂ) •
      raw N (NeZero.pos N) (j + 1) cuspOneMatrix n)

@[simp] theorem printedCoeffMap_apply (N j : ℕ) [NeZero N] (n : ℕ)
    (f : Forms N (j + 1)) :
    printedCoeffMap N j n f =
      (Real.sqrt (((2 * j + 1).factorial : ℝ) /
        (4 * Real.pi) ^ (2 * j + 1)) : ℂ) *
        sieveCoeff N (NeZero.pos N) (j + 1) f cuspOneMatrix n := by
  rfl

/-- Positive-frequency branch of the original cusp-one packet. The phase
is the literal `dephase 1 A N n` expression. Restriction to an actual
oldspace `S` is `(packetMap N j A J b).comp S.subtype`. -/
def packetMap (N j A : ℕ) [NeZero N] (J : Finset ℕ) (b : ℕ → ℂ) :
    Forms N (j + 1) →ₗ[ℂ] ℂ :=
  ∑ n ∈ J,
    (b n * P3Period64NativeReconstructionSourceOnly.e
      (-((1 * (A : ℤ) * (n : ℤ) : ℤ) : ℝ) / (N : ℝ))) •
      printedCoeffMap N j (A * n)

@[simp] theorem packetMap_apply (N j A : ℕ) [NeZero N]
    (J : Finset ℕ) (b : ℕ → ℂ) (f : Forms N (j + 1)) :
    packetMap N j A J b f =
      ∑ n ∈ J,
        b n * P3Period64NativeReconstructionSourceOnly.e
          (-((1 * (A : ℤ) * (n : ℤ) : ℤ) : ℝ) / (N : ℝ)) *
          ((Real.sqrt (((2 * j + 1).factorial : ℝ) /
            (4 * Real.pi) ^ (2 * j + 1)) : ℂ) *
            sieveCoeff N (NeZero.pos N) (j + 1) f cuspOneMatrix (A * n)) := by
  simp only [packetMap, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, printedCoeffMap_apply]

private theorem finite_complex_cauchy
    {κ : Type*} [Fintype κ] (u v : κ → ℂ) :
    ‖∑ j, u j * v j‖ ^ 2 ≤
      (∑ j, ‖u j‖ ^ 2) * ∑ j, ‖v j‖ ^ 2 := by
  have hnorm : ‖∑ j, u j * v j‖ ≤ ∑ j, ‖u j‖ * ‖v j‖ := by
    simpa only [norm_mul] using norm_sum_le Finset.univ (fun j => u j * v j)
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖u j‖) (fun j => ‖v j‖))

/-- Formula (2): the actual unit dilations are evaluated by the same two
linear functionals.  All packet expansion coefficients remain inside their
original finite sums.  No continuity assumption on either functional is
needed because the orthonormal expansion is finite. -/
private theorem finite_cauchy_parseval_packet
    {E ι τ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [Fintype ι] [Fintype τ]
    (e : OrthonormalBasis ι ℂ E) (f : τ → E)
    (hf : ∀ d, ‖f d‖ = 1) (ξ : ι → τ → ℂ)
    (hExpand : ∀ i, e i = ∑ d, ξ i d • f d)
    (LA L1 : E →ₗ[ℂ] ℂ) (lam : τ → ℂ) (Λ : ℝ)
    (hlam : ∀ d, ‖lam d‖ ≤ Λ)
    (hRemove : ∀ d, LA (f d) = lam d * L1 (f d)) :
    (∑ i, ‖LA (e i)‖ ^ 2) ≤
      (Fintype.card τ : ℝ) * (∑ i, ∑ d, ‖ξ i d‖ ^ 2) * Λ ^ 2 *
        ∑ i, ‖L1 (e i)‖ ^ 2 := by
  classical
  let S : ℝ := ∑ i, ‖L1 (e i)‖ ^ 2
  have hEval (x : E) : L1 x = ∑ i, e.repr x i * L1 (e i) := by
    calc
      L1 x = L1 (∑ i, e.repr x i • e i) := congrArg L1 (e.sum_repr x).symm
      _ = _ := by simp only [map_sum, map_smul, smul_eq_mul]
  have hL1 (d : τ) : ‖L1 (f d)‖ ^ 2 ≤ S := by
    have hParseval : (∑ i, ‖e.repr (f d) i‖ ^ 2) = 1 := by
      calc
        (∑ i, ‖e.repr (f d) i‖ ^ 2) = ‖f d‖ ^ 2 := by
          simpa only [e.repr_apply_apply] using e.sum_sq_norm_inner_right (f d)
        _ = 1 := by rw [hf d, one_pow]
    rw [hEval (f d)]
    simpa only [hParseval, one_mul] using
      finite_complex_cauchy (fun i => e.repr (f d) i) (fun i => L1 (e i))
  have hLA (d : τ) : ‖LA (f d)‖ ^ 2 ≤ Λ ^ 2 * S := by
    rw [hRemove d, norm_mul, mul_pow]
    exact (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (hlam d) 2) (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (hL1 d) (sq_nonneg Λ))
  have hSum : (∑ d, ‖LA (f d)‖ ^ 2) ≤ (Fintype.card τ : ℝ) * (Λ ^ 2 * S) := by
    calc
      (∑ d, ‖LA (f d)‖ ^ 2) ≤ ∑ _d : τ, Λ ^ 2 * S :=
        Finset.sum_le_sum (fun d _ => hLA d)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hRow (i : ι) :
      ‖LA (e i)‖ ^ 2 ≤
        (∑ d, ‖ξ i d‖ ^ 2) * ((Fintype.card τ : ℝ) * (Λ ^ 2 * S)) := by
    have hExpandLA : LA (e i) = ∑ d, ξ i d * LA (f d) := by
      rw [hExpand i]
      simp only [map_sum, map_smul, smul_eq_mul]
    rw [hExpandLA]
    exact (finite_complex_cauchy (ξ i) (fun d => LA (f d))).trans
      (mul_le_mul_of_nonneg_left hSum (Finset.sum_nonneg (fun d _ => sq_nonneg _)))
  calc
    (∑ i, ‖LA (e i)‖ ^ 2) ≤
        ∑ i, (∑ d, ‖ξ i d‖ ^ 2) * ((Fintype.card τ : ℝ) * (Λ ^ 2 * S)) :=
      Finset.sum_le_sum (fun i _ => hRow i)
    _ = (Fintype.card τ : ℝ) * (∑ i, ∑ d, ‖ξ i d‖ ^ 2) * Λ ^ 2 * S := by
      rw [← Finset.sum_mul]
      ring


private theorem original_dephase_cancel (N A n : ℕ) :
    P3Period64NativeReconstructionSourceOnly.e (-((A : ℝ) * n) / N) *
        P3Period64NativeReconstructionSourceOnly.e (((A : ℝ) - 1) * n / N) =
      P3Period64NativeReconstructionSourceOnly.e (-(n : ℝ) / N) := by
  rw [← P3Period64NativeReconstructionSourceOnly.e_add]
  congr 1
  ring

/-- The original ABL coefficient relation is applied before the finite packet
is chosen. Its cusp-one phase cancels the literal manuscript dephasing.
This deduction preserves the same coefficients and every cancellation in J. -/
private theorem packetMap_of_original_abl
    (N j A : ℕ) [NeZero N] (f : Forms N (j + 1)) (lam : ℂ)
    (hABL : ∀ n : ℕ, 0 < n → n.Coprime A →
      sieveCoeff N (NeZero.pos N) (j + 1) f cuspOneMatrix (A * n) =
        lam * P3Period64NativeReconstructionSourceOnly.e
          (((A : ℝ) - 1) * n / N) *
          sieveCoeff N (NeZero.pos N) (j + 1) f cuspOneMatrix n)
    (J : Finset ℕ) (b : ℕ → ℂ)
    (hJ : ∀ n ∈ J, 0 < n ∧ n.Coprime A) :
    packetMap N j A J b f = lam * packetMap N j 1 J b f := by
  simp only [packetMap_apply, Int.cast_mul, Int.cast_natCast, Nat.cast_one, one_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  rw [hABL n (hJ n hn).1 (hJ n hn).2]
  calc
    _ = lam * (b n *
        (P3Period64NativeReconstructionSourceOnly.e (-((A : ℝ) * n) / N) *
          P3Period64NativeReconstructionSourceOnly.e (((A : ℝ) - 1) * n / N)) *
        ((Real.sqrt (((2 * j + 1).factorial : ℝ) /
          (4 * Real.pi) ^ (2 * j + 1)) : ℂ) *
          sieveCoeff N (NeZero.pos N) (j + 1) f cuspOneMatrix n)) := by ring
    _ = _ := by rw [original_dephase_cancel]

/-- The manuscript's finite oldspace comparison on the actual holomorphic
Petersson space and its actual cusp-one Fourier coefficients.

The orthonormal oldspace, unit dilations, expansion and original ABL
coefficient relation remain explicit classical inputs. The relative packet
inequality is proved here. This theorem does not instantiate the complete
original spectral decomposition or assert the full S03 discrete bound. -/
theorem holomorphic_oldspace_packet_le
    (N j : ℕ) [NeZero N]
    {ι τ : Type*} [Fintype ι] [Fintype τ]
    (S : Submodule ℂ (Forms N (j + 1)))
    (e : OrthonormalBasis ι ℂ S) (f : τ → S)
    (hf : ∀ d, ‖f d‖ = 1) (ξ : ι → τ → ℂ)
    (hExpand : ∀ i, e i = ∑ d, ξ i d • f d)
    (A : ℕ) (_hA : 0 < A) (_hAN : A.Coprime N)
    (lam : τ → ℂ) (Λ : ℝ) (hlam : ∀ d, ‖lam d‖ ≤ Λ)
    (hABL : ∀ d (n : ℕ), 0 < n → n.Coprime A →
      sieveCoeff N (NeZero.pos N) (j + 1) (f d : Forms N (j + 1))
          cuspOneMatrix (A * n) =
        lam d * P3Period64NativeReconstructionSourceOnly.e
          (((A : ℝ) - 1) * n / N) *
          sieveCoeff N (NeZero.pos N) (j + 1) (f d : Forms N (j + 1))
            cuspOneMatrix n)
    (J : Finset ℕ) (b : ℕ → ℂ)
    (hJ : ∀ n ∈ J, 0 < n ∧ n.Coprime A) :
    (∑ i, ‖packetMap N j A J b (e i : Forms N (j + 1))‖ ^ 2) ≤
      (Fintype.card τ : ℝ) * (∑ i, ∑ d, ‖ξ i d‖ ^ 2) * Λ ^ 2 *
        ∑ i, ‖packetMap N j 1 J b (e i : Forms N (j + 1))‖ ^ 2 := by
  exact finite_cauchy_parseval_packet e f hf ξ hExpand
    ((packetMap N j A J b).comp S.subtype)
    ((packetMap N j 1 J b).comp S.subtype) lam Λ hlam
    (fun d => packetMap_of_original_abl N j A (f d) (lam d) (hABL d) J b hJ)


end
end ImbalancedChen.Part3.ActualHolomorphicPacket20261209
