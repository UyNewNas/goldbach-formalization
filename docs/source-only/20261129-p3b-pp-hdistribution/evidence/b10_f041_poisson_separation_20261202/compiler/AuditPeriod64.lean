import ImbalancedChen.P3BM001ActualSquareE2W4PoissonNormalized
import ImbalancedChen.Part3NativePeriod64Reconstruction
import ImbalancedChen.Part3ActualWeightedSpectralBudget

open ImbalancedChen.Part3.M001
open ImbalancedChen.Part3.ActualPoissonNormalizedFSourceOnly (point)
open P3Period64NativeReconstructionSourceOnly
open P3ActualWeightedSpectralBudgetSourceOnly

#check f041ActualBeta_signedPoissonBlock_eq_normalized
#check actual_global_separation_hasSum
#check actual_common_packet_hasSum
#check betaMode_finset_l2
#check actual_uniform_weighted_l1
#check actual_square_budget_absorbed

example (t v w z : ℝ) : point t v w z = point4 t v w z := rfl

example (rho sigma : ℝ) (mode : Fin 4 → ℤ) :
    actualCoeff rho sigma mode = actualSampleCoeff rho sigma mode := by
  exact actualCoeff_eq_fourier_sample rho sigma mode

#print axioms actual_global_separation_hasSum
#print axioms actual_common_packet_hasSum
#print axioms betaMode_finset_l2
#print axioms actual_uniform_weighted_l1
#print axioms actual_square_budget_absorbed
