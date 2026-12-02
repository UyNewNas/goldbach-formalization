import ImbalancedChen.P5OriginalStartsMangoldtCollisionPayment
import ImbalancedChen.P2OriginalLowerWRoundedScalarBound

/-!
The manuscript collision deletion is paid on the literal rounded W
cell and the actual smooth full-von-Mangoldt discrepancy.

The physical rho, small-beta carrier, exact primitive mean, grouped
multiplicity and original external scalar are all retained. The eventual
threshold precedes the smooth parameter, cell, mesh width and capacities.
The two remaining geometric arguments are the actual rough-rank and
complete-endpoint bounds supplied by the retained W owner, rather than
an assumed analytic error estimate. Whole-cell summation and the surviving
signed tensor's distribution estimate remain separate obligations.
-/

namespace ImbalancedChen.P5OriginalStartsSmoothTail

noncomputable section
open Filter
open scoped Classical BigOperators Topology
open P2LowerFiniteCellRounding (label cell «universe»)
open P2LowerFiniteCellBetaCompiler (rho)
open P5OriginalStartsCommonBetaCount
  (ordinaryNu rootLevel commonCap commonPresieve commonBetaLevel)
open P2OriginalLowerWRoundedAllocation (roundedWBins)
open Part3.ActualWFineWordAdapter (flatten)
open P2OriginalLowerWRoundedCollisionFiber
  (scalar moduli groupedCoefficient endpointCap original_rounded_W_tensor_collision_bound)
open P2OriginalLowerWRoundedScalarBound
  (uniformScalarBound uniformScalarBound_nonneg scalar_nonneg original_rounded_W_scalar_le_of_rank)

/-- Uniform collision payment for the same actual W cell, once its
original owner-supplied rank and complete endpoint have been instantiated.
The fixed scalar budget depends only on epsilon, never on N or the word. -/
theorem eventually_original_rounded_W_Mangoldt_collision_paid
    (epsilon : ℝ) (hepsilon : 0 < epsilon) (J : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ (kappa : ℝ) (retain : List ℕ → Bool)
      (z tau A B C : ℝ) (d : ℕ),
      0 < tau →
      d ∈ «universe» N (commonCap N) (commonPresieve epsilon N) z →
      (flatten (roundedWBins N tau A B C d)).Perm ((label N tau d).map Int.toNat) →
      d.primeFactorsList.length ≤ actualRoughVectorRankBound (ordinaryNu * epsilon ^ 2) →
      endpointCap N epsilon tau A B C d ≤ N →
      |(∑ s ∈ actualSmallRosserSupport N (commonCap N) (commonPresieve epsilon N),
          ∑ r ∈ cell N (commonCap N) (commonPresieve epsilon N) z tau d,
            rho retain N (commonCap N) (commonPresieve epsilon N) z tau
              (commonBetaLevel epsilon N) (s * r) *
              finitePrimitiveDiscrepancy (Finset.range (2 * N + 1))
                (singletonSmoothMangoldtWeight kappa N) N (s * r)) -
        scalar N tau A B C d *
          (∑ q ∈ moduli retain N epsilon z tau A B C d,
            groupedCoefficient retain N epsilon z tau A B C d q *
              finitePrimitiveDiscrepancy (Finset.range (2 * N + 1))
                (singletonSmoothMangoldtWeight kappa N) N q)| ≤
        (N : ℝ) / Real.log (N : ℝ) ^ J := by
  have heta : 0 < ordinaryNu * epsilon ^ 2 :=
    mul_pos (by norm_num [ordinaryNu]) (sq_pos_of_pos hepsilon)
  filter_upwards [eventually_singletonSmoothMangoldt_roughSquare_logAccuracy
      (ordinaryNu * epsilon ^ 2) heta J (uniformScalarBound epsilon)
        (uniformScalarBound_nonneg epsilon), eventually_ge_atTop (2 : ℕ)]
    with N hpay hN
  intro kappa retain z tau A B C d htau hd hperm hrank hcap
  have hNreal : 1 < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  let H := fun q => finitePrimitiveDiscrepancy (Finset.range (2 * N + 1))
    (singletonSmoothMangoldtWeight kappa N) N q
  let T := ∑ q ∈ roughSquareExceptions (endpointCap N epsilon tau A B C d)
    (commonPresieve epsilon N), (q.divisors.card : ℝ) ^ 2 * |H q|
  have hT : 0 ≤ T := Finset.sum_nonneg (fun _ _ => by positivity)
  have hscalar : |scalar N tau A B C d| ≤ uniformScalarBound epsilon := by
    rw [abs_of_nonneg (scalar_nonneg N tau A B C d)]
    exact original_rounded_W_scalar_le_of_rank tau A B C hrank hperm
  have hpresieve : commonPresieve epsilon N =
      (N : ℝ) ^ (ordinaryNu * epsilon ^ 2) := by
    unfold commonPresieve rootLevel
    rw [← Real.rpow_mul (Nat.cast_nonneg N)]
  have hpaid := hpay kappa (endpointCap N epsilon tau A B C d) hcap
  rw [← hpresieve] at hpaid
  exact (original_rounded_W_tensor_collision_bound retain hNreal epsilon z tau A B C
    htau hd hperm H).trans ((mul_le_mul_of_nonneg_right hscalar hT).trans hpaid)

end

end ImbalancedChen.P5OriginalStartsSmoothTail
