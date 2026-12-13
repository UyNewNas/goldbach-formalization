import ImbalancedChen.F096FactoredData
import Mathlib.Tactic

/-!
SOURCE_ONLY until kernel replay. Finite arithmetic of the factorized
payload. These statements certify only integer aggregation, not that the
payload encloses logarithms. No native_decide.
-/
namespace ImbalancedChen.F096FactoredData
open scoped BigOperators

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- Split into actual strips before kernel reduction, avoiding a single
17,572-row proof term and repeated real-log interpretation. -/
theorem strip_checks (i : Fin 186) :
    stripSum true i = strip0 i ∧ stripSum false i = strip1 i := by
  fin_cases i <;> decide +kernel

theorem total0 : (∑ i : Fin 186, strip0 i) = 2532894246921556841812 := by
  decide +kernel

theorem total1 : (∑ i : Fin 186, strip1 i) = 4593331659993320210655 := by
  decide +kernel

theorem strict0 : 2095161 * Q < (∑ i : Fin 186, stripSum true i) * 1000000000 := by
  simp only [(fun i => (strip_checks i).1), total0]
  norm_num [Q]

theorem strict1 : 3799514 * Q < (∑ i : Fin 186, stripSum false i) * 1000000000 := by
  simp only [(fun i => (strip_checks i).2), total1]
  norm_num [Q]

end ImbalancedChen.F096FactoredData
