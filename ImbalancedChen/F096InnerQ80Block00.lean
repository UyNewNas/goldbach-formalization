import ImbalancedChen.F096InnerQ80
namespace ImbalancedChen.F096InnerQ80
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
theorem checkedBlock00 (i : Fin 16) :
    StripChecked (Fin.castLE (by decide : 16 ≤ 186) i) := by
  fin_cases i <;> decide +kernel
end ImbalancedChen.F096InnerQ80
