import ImbalancedChen.CurrentNumericalTransfer
import Mathlib.Tactic.NormNum

namespace ImbalancedChen
noncomputable section

/-! Exact scalar endpoint acceptance for the 2026-11-06 manuscript.
    These propositions do not assert that the certificate integrals attain
    the displayed endpoints or that real sieve coefficients exist. -/

def short1106Eup : ℝ :=
  9979702576710911234850619807816847864907359959 /
  1475913550962201227946780619099353215139840000

def short1106u : ℝ :=
  145007961227048312210593427530128000784681 /
  11807308407697609823574244952794825721118720000

def short1106Rbase : ℝ :=
  1345575129530003739571681432301188857312754737 /
  685738127494661151198444592354557952000000000

def short1106Bbase : ℝ :=
  2504748318091942808229694219379799307550987 /
  5485905019957289209587556738836463616000000000

def short1106Delta : ℝ := 37237 / 62500000

theorem short_1106_upper_strict_scalar_margin :
    (96522 : ℝ) / 1000000000000 <
       currentK - short1106Eup - 2 * short1106u := by
  norm_num [currentK, short1106Eup, short1106u]

theorem short_1106_lower_strict_scalar_margin :
    (49061 : ℝ) / 10000000000000 <
      (short1106Rbase + short1106Delta) -
      2 * (short1106Bbase + short1106Delta / 8) - currentC := by
  norm_num [short1106Rbase, short1106Bbase, short1106Delta, currentC]

#print axioms short_1106_upper_strict_scalar_margin
#print axioms short_1106_lower_strict_scalar_margin
end
end ImbalancedChen
