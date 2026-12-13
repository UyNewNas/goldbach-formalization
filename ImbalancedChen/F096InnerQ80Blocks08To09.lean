import ImbalancedChen.F096InnerQ80
namespace ImbalancedChen.F096InnerQ80
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
theorem checkedBlock08 (i : Fin 16) :
    StripChecked (⟨128+i.val, by omega⟩ : Fin 186) := by
  fin_cases i <;> decide +kernel
theorem checkedBlock09 (i : Fin 16) :
    StripChecked (⟨144+i.val, by omega⟩ : Fin 186) := by
  fin_cases i <;> decide +kernel
end ImbalancedChen.F096InnerQ80
