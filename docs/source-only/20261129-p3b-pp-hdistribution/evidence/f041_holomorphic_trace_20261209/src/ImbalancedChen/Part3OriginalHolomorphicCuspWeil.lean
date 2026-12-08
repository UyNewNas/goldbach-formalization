import ImbalancedChen.Part3OriginalHolomorphicCuspFilter
import ImbalancedChen.Part3PolynomialResidueDivisorBound
import MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryCompleteWeil
import MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryDivisorMean
import Mathlib.Analysis.PSeries

namespace ImbalancedChen.Part3.OriginalHolomorphicCuspFilter20261112

noncomputable section
open scoped MatrixGroups
open OriginalSmoothPoissonTail (kloosterman)
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
  (completeKloosterman completeKloosterman_eq completeKloosterman_weil fouvryTau_two)

def denominatorWeilBound (m : ℤ) (C : ℕ+) : ℝ :=
  ((C : ℕ).divisors.card : ℝ) * Real.sqrt m.natAbs * Real.sqrt (C : ℕ)

private theorem complete_weil_fixed_mark (C : ℕ+) (h m : ℤ) (hm : m ≠ 0) :
    ‖kloosterman C h m‖ ≤ denominatorWeilBound m C := by
  let d := (C : ℕ).gcd (h.natAbs.gcd m.natAbs)
  have hd : d ∣ m.natAbs :=
    (Nat.gcd_dvd_right (C : ℕ) _).trans (Nat.gcd_dvd_right _ _)
  have hle : (d : ℝ) ≤ (m.natAbs : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.mpr hm) hd
  have hphysical : kloosterman C h m = completeKloosterman C (h : ZMod C) m := by
    rw [OriginalSmoothPoissonTail.Physical.kloosterman_eq_zmod, completeKloosterman_eq]
  calc
    ‖kloosterman C h m‖ ≤
        ((C : ℕ).divisors.card : ℝ) * Real.sqrt d * Real.sqrt (C : ℕ) := by
      rw [hphysical]
      exact completeKloosterman_weil (C : ℕ) h m
    _ ≤ denominatorWeilBound m C := by
      unfold denominatorWeilBound
      gcongr

/-- The original all-cusp residue sum is bounded for every signed second
frequency, with the full level cost from the original finite filter. -/
theorem cuspSum_weil_bound (N : ℕ) [NeZero N] (C : ℕ+) (g : SL(2, ℤ))
    (m n : ℤ) (hm : m ≠ 0) :
    ‖cuspSum N C g m n‖ ≤ (N : ℝ) * denominatorWeilBound m C :=
  cuspSum_bound N C g m n (by unfold denominatorWeilBound; positivity)
    (fun h => complete_weil_fixed_mark C h m hm)

/-- The cost for the actual (C^{-2}) layer is summable at weight two.
The same majorant applies to all higher weights. -/
theorem denominatorWeilBound_summable (m : ℤ) :
    Summable (fun C : ℕ+ => denominatorWeilBound m C / (C : ℝ)^2) := by
  obtain ⟨T, _, hT⟩ :=
    PolynomialResidueDivisorBound.fouvryTau_le_const_rpow (k := 2) (by norm_num)
      (show (0 : ℝ) < 1/4 by norm_num)
  have summableNat : Summable (fun C : ℕ => (C : ℝ)^(-5/4 : ℝ)) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  have summablePNat : Summable (fun C : ℕ+ => (C : ℝ)^(-5/4 : ℝ)) :=
    summableNat.comp_injective Subtype.val_injective
  refine (summablePNat.mul_left (T * Real.sqrt m.natAbs)).of_nonneg_of_le
    (fun C => by unfold denominatorWeilBound; positivity) ?_
  intro C
  have hC : 0 < (C : ℝ) := by exact_mod_cast C.property
  have hτ : ((C : ℕ).divisors.card : ℝ) ≤ T * (C : ℝ)^(1/4 : ℝ) := by
    simpa only [fouvryTau_two] using hT (C : ℕ) C.property
  have hpow : (C : ℝ)^(1/4 : ℝ) * Real.sqrt (C : ℕ) / (C : ℝ)^2 =
      (C : ℝ)^(-5/4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hC, ← Real.rpow_natCast, ← Real.rpow_sub hC]
    congr 1
    norm_num
  calc
    _ ≤ (T * (C : ℝ)^(1/4 : ℝ) * Real.sqrt m.natAbs * Real.sqrt (C : ℕ)) /
        (C : ℝ)^2 := by
      unfold denominatorWeilBound
      gcongr
    _ = (T * Real.sqrt m.natAbs) *
        ((C : ℝ)^(1/4 : ℝ) * Real.sqrt (C : ℕ) / (C : ℝ)^2) := by ring
    _ = _ := by rw [hpow]

end
end ImbalancedChen.Part3.OriginalHolomorphicCuspFilter20261112
