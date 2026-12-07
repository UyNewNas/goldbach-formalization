import AnalyticNumberTheory.PrimeDistribution.PrimeNumberTheorem
import MathlibNt.SieveTheory.Arithmetic.MertensTheorem
import MathlibNt.SieveTheory.Arithmetic.PrimeReciprocalLogScale
import MathlibNt.SieveTheory.LiLiuPrereqBuchstabBounds
import MathlibNt.SieveTheory.LiLiuPrereqWFFundamentalLemma
import MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiUpperRosserAllDepth
import MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma147JurkatRichertInterval
import MathlibNt.AnalyticNumberTheory.BombieriVinogradov.Bombieri1965Richert418Unconditional
import ImbalancedChen.ActualRosserResidualDensity
import ImbalancedChen.ActualCompactEulerNormalization
import ImbalancedChen.ActualPrimeReciprocalMass
import ImbalancedChen.Part3PrimeAPDistribution

/-!
# Mainline C external-input boundary (1106 manuscript, S1/S2)

The exact existing constants are exported, not reproved. The source ledger
docs/dev/mainline-c-external-inputs/README.md records their provenance,
scope and acceptance evidence. No new mathematical assumptions are
introduced. The manuscript-specific applications (same physical rho,
moving residue, policy trees, marked transitions, error reserves) are
NOT external results. For missing-cache Buchstab and B-to-C contracts, see the separate modules
listed in the ledger. Do not rebuild classical proofs merely to use them.
-/
namespace ImbalancedChen.MainlineC.ExternalInputs

-- Classical prime distribution and Euler normalization.
export AnalyticNumberTheory.PrimeDistribution (primeCounting_asymptotic_real)
export MathlibNt.SieveTheory.MertensTheorem
  (mertens_second_theorem mertens_product_formula)
export MathlibNt.SieveTheory.PrimeReciprocalLogScale
  (tendsto_primeReciprocalLogInterval)

-- Classical Buchstab function and rough count on the provider's exact range.
export LiLiuPrereqBuchstab
  (buchstab buchstab_eq_one_div buchstab_eq_log_div mul_buchstab_eq_integral
   buchstab_bounds buchstab_le_one one_half_le_buchstab)

-- Literal Rosser coefficients and the external fundamental lemma.
export MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
  (lowerWeight upperWeight lowerWeight_boundedOne upperWeight_boundedOne
   lowerWeight_active upperWeight_active lowerWeight_divisor_sum_le_coprime
   upperWeight_divisor_sum_ge_coprime exists_smallWeight_source_density_sandwich)
export MathlibNt.SieveTheory
  (upperRosserDensity_at_natCeil_of_allDepth
   exists_lowerRosserDensity_continuousLowerFactor_of_suzuki_literal_allDepth_uniform_in_S_of_source)

-- Classical below-half distribution only, not the manuscript's signed PP.
export AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418
  (standardBombieriVinogradov)

end ImbalancedChen.MainlineC.ExternalInputs

namespace ImbalancedChen.MainlineC.Reuse
-- Actual project-side adaptations: use them directly instead of rebuilding
-- the above classical theory or repeating already implemented adapters.
export ImbalancedChen
  (tendsto_actualPrimeReciprocalMass
   exists_actualSmallEulerProduct_compact_uniform_threshold
   exists_actualSmallRosser_density_sandwich
   actualSmallRosser_sandwich_nat
   actualSmallRosserMinus_abs_le_one actualSmallRosserPlus_abs_le_one
   exists_actualSmallRosserPlusDensity_quotient_compact_normalized_threshold
   exists_actualSmallRosserMinusDensity_quotient_compact_normalized_threshold
   part3_sum_abs_primeAPError_log_saving part3_abs_sum_mul_primeAPError_log_saving
   part3_abs_sum_mul_primeAPIntervalError_log_saving)
end ImbalancedChen.MainlineC.Reuse
