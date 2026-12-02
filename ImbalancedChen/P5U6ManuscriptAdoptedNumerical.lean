import ImbalancedChen.Certificates.F084Sixth.BlockF00
import ImbalancedChen.Certificates.F084Sixth.BlockF01
import ImbalancedChen.Certificates.F084Sixth.BlockF02
import ImbalancedChen.Certificates.F084Sixth.BlockF03
import ImbalancedChen.Certificates.F084Sixth.BlockF04
import ImbalancedChen.Certificates.F084Sixth.BlockF05
import ImbalancedChen.Certificates.F084Sixth.BlockF06
import ImbalancedChen.Certificates.F084Sixth.BlockF07
import ImbalancedChen.Certificates.F084Sixth.BlockF08
import ImbalancedChen.Certificates.F084Sixth.BlockF09
import ImbalancedChen.Certificates.F084Sixth.BlockF10
import ImbalancedChen.Certificates.F084Sixth.BlockF11
import ImbalancedChen.Certificates.F084Sixth.BlockF12
import ImbalancedChen.Certificates.F084Sixth.BlockF13
import ImbalancedChen.Certificates.F084Sixth.BlockF14
import ImbalancedChen.Certificates.F084Sixth.BlockF15
import ImbalancedChen.Certificates.F084Sixth.BlockT00
import ImbalancedChen.Certificates.F084Sixth.BlockT01
import ImbalancedChen.Certificates.F084Sixth.BlockT02
import ImbalancedChen.Certificates.F084Sixth.BlockT03
import ImbalancedChen.Certificates.F084Sixth.BlockT04
import ImbalancedChen.Certificates.F084Sixth.BlockT05
import ImbalancedChen.Certificates.F084Sixth.BlockT06
import ImbalancedChen.Certificates.F084Sixth.BlockT07
import ImbalancedChen.Certificates.F084Sixth.BlockT08
import ImbalancedChen.Certificates.F084Sixth.BlockT09
import ImbalancedChen.Certificates.F084Sixth.BlockT10
import ImbalancedChen.Certificates.F084Sixth.BlockT11
import ImbalancedChen.Certificates.F084Sixth.BlockT12
import ImbalancedChen.Certificates.F084Sixth.BlockT13
import ImbalancedChen.Certificates.F084Sixth.BlockT14
import ImbalancedChen.Certificates.F084Sixth.BlockT15
import ImbalancedChen.P5U6ManuscriptHarmonic
import ImbalancedChen.P5OriginalS1SixthBudget

/-! A directed lower bound for the actual adopted F084 sixth-pair kernel. -/

namespace ImbalancedChen.P5U6CausalLevelGeometry

open Filter
open scoped BigOperators Topology

theorem sum_sixthGridNumerator_eq :
    (∑ i : SixthGridIndex, sixthGridNumerator i) = 3650154368229470186643792 := by
  have hfalse (i : Fin 16) :
      sixthGridBlockNumerator false i = (![133478286309623983172000, 125142008613887065670036, 117399022240433195844984, 110157387511847642423347,
        103338974250089444911228, 96876621513785369454028, 90711677780021578483441, 84792089526608562831740,
        79071384093104428427719, 73506803221514723547950, 68058704492557843372524, 62674747797943148605949,
        57285123055225035166577, 52177518785068837814105, 47414714432677666284039, 42949257759774601622936] : Fin 16 → ℤ) i := by
    fin_cases i
    · exact sixthGridBlockF00
    · exact sixthGridBlockF01
    · exact sixthGridBlockF02
    · exact sixthGridBlockF03
    · exact sixthGridBlockF04
    · exact sixthGridBlockF05
    · exact sixthGridBlockF06
    · exact sixthGridBlockF07
    · exact sixthGridBlockF08
    · exact sixthGridBlockF09
    · exact sixthGridBlockF10
    · exact sixthGridBlockF11
    · exact sixthGridBlockF12
    · exact sixthGridBlockF13
    · exact sixthGridBlockF14
    · exact sixthGridBlockF15
  have htrue (i : Fin 16) :
      sixthGridBlockNumerator true i = (![199544718398100623617623, 189471340430088909780072, 180185507092133390343631, 171634870874976434092741,
        163728325795958320552417, 156384522085165235519666, 149534342857711447505092, 143118021453542915257980,
        137084056646352709730512, 131386840370545931551466, 125986927228439263031372, 120848835647126043454811,
        115941031681467319039272, 111235310247004696440474, 106705932726015280299205, 102329463310678538794855] : Fin 16 → ℤ) i := by
    fin_cases i
    · exact sixthGridBlockT00
    · exact sixthGridBlockT01
    · exact sixthGridBlockT02
    · exact sixthGridBlockT03
    · exact sixthGridBlockT04
    · exact sixthGridBlockT05
    · exact sixthGridBlockT06
    · exact sixthGridBlockT07
    · exact sixthGridBlockT08
    · exact sixthGridBlockT09
    · exact sixthGridBlockT10
    · exact sixthGridBlockT11
    · exact sixthGridBlockT12
    · exact sixthGridBlockT13
    · exact sixthGridBlockT14
    · exact sixthGridBlockT15
  rw [sum_sixthGridNumerator_eq_blocks]
  rw [Fintype.univ_bool, Finset.sum_pair (by decide : true ≠ false)]
  simp only [htrue, hfalse]
  decide +kernel

theorem manuscriptAdoptedIntegral_ge_30193_div_10000 :
    (30193 : ℝ) / 10000 ≤ manuscriptAdoptedIntegral := by
  have hbound := sum_sixthGridNumerator_le_integral
  rw [sum_sixthGridNumerator_eq] at hbound
  exact (show (30193 : ℝ) / 10000 ≤ (3650154368229470186643792 : ℤ) / (2 ^ 80 : ℝ) by
    norm_num).trans hbound

/-- The certified endpoint is already a strict lower bound for the
unpaired reciprocal-totient sum on all sufficiently large targets. -/
theorem eventually_manuscriptPrimeHarmonic_gt_30193_div_10000 :
    ∀ᶠ N : ℕ in atTop, (30193 : ℝ) / 10000 < manuscriptPrimeHarmonic N := by
  have hbound := sum_sixthGridNumerator_le_integral
  rw [sum_sixthGridNumerator_eq] at hbound
  have hlt : (30193 : ℝ) / 10000 < manuscriptAdoptedIntegral :=
    (show (30193 : ℝ) / 10000 < (3650154368229470186643792 : ℤ) / (2 ^ 80 : ℝ) by
      norm_num).trans_le hbound
  exact tendsto_manuscriptPrimeHarmonic.eventually_const_lt hlt

theorem s1BaselineWithManuscriptAdoptedSixth_gt :
    (973 : ℝ) / 500 <
      P5OriginalCoefficientArithmetic.s1BaselineWithSixth manuscriptAdoptedIntegral :=
  P5OriginalCoefficientArithmetic.s1BaselineWithSixth_gt_of_floor
    manuscriptAdoptedIntegral_ge_30193_div_10000

end ImbalancedChen.P5U6CausalLevelGeometry
