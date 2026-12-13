import V4F023Actual
import ImbalancedChen.P1Full87ActualTaggedCoefficient

/-! V4 F023: exact named historical coefficient binding, SOURCE_ONLY
until a joint environment compiles this module and independently replays it.
No equality to a revised keep/tag policy is asserted. The historical
existential schedule and archive admission remain those of F023.tag. -/

namespace ImbalancedChen.V4F023

open P5OriginalCommonRefinedConstructor (OriginalData)
open P1Full87ActualCompilerReads (keep tag)

/-- At the literal cutoff the named historical coefficient is precisely
the finite reconstructed coefficient with its own actual keep and tag.
This is a definitional binding, not transport to a different selector. -/
theorem named_rho_eq_actual (delta : ℝ) (n : ℕ) (d : OriginalData)
    (m N cap : ℕ) (w tau L : ℝ) :
    P1Full87ActualTaggedCoefficient.rho delta n d m N cap
      w (cutoff N) tau L =
    rho (keep delta n d m N) (tag delta n d m N) N cap w tau L := by
  rfl

/-- Same-coefficient pointwise and nonnegative conclusion for the named
historical family. The parameters are not newly selected; callers must
use the original admissible schedule (including the even-target premise).
The strict nonzero support bound and density claim stay with F023.tag. -/
theorem named_pointwise_and_nonneg (delta : ℝ) (n : ℕ) (d : OriginalData)
    (m N cap : ℕ) (w tau L : ℝ)
    (hL : 1 < L) (hwL : w ≤ L) (hwz : w ≤ cutoff N)
    (hzcap : cutoff N ≤ (cap : ℝ)) (k : ℤ) :
    0 ≤ actualSmallRoughIndicator N (cutoff N) k ∧
    actualSmallRoughIndicator N (cutoff N) k ≤
      physicalDivisorSum (support N cap w)
        (P1Full87ActualTaggedCoefficient.rho delta n d m N cap
          w (cutoff N) tau L) k.natAbs := by
  rw [named_rho_eq_actual]
  exact ⟨actualSmallRoughIndicator_nonneg N (cutoff N) k,
    (physical_properties (keep delta n d m N) (tag delta n d m N)
      N cap w tau L hL hwL hwz hzcap).1 k⟩

end ImbalancedChen.V4F023
