import ImbalancedChen.F096FactoredData
import ImbalancedChen.F096FullFibreQ80
import ImbalancedChen.Certificates.PairedV2Data

namespace ImbalancedChen.F096FactoredBinding

open ImbalancedChen.Certificates
open PairedV2
open P2OriginalQ80PairedLogPayload
open P2HistoricQ80DefectLookup P2HistoricLogPointInterpreter

abbrev D := Fin 186

def tFactor (i : D) : I80 :=
  (I80.point (manuscriptK/8)).mul
    (logI (tUpper (326+i.val) / tLower (326+i.val)))

def uFactor (j : Fin 191) : I80 :=
  let l := uLower (321+j.val)
  let r := uUpper (321+j.val)
  let f := (I80.point (1/manuscriptA)).mul (logI (r/l))
  let g := (I80.point (1/r)).mul ((I80.point 2).add (logI (r/manuscriptA)))
  let h := (I80.point (1/l)).mul ((I80.point 2).add (logI (l/manuscriptA)))
  (f.add g).sub h

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- The 186 lower t factors are checked separately, including interval order. -/
theorem t_checks (i : D) :
    (F096FactoredData.tLowerNum i : ℤ) = (tFactor i).lo ∧
    (tFactor i).lo ≤ (tFactor i).hi := by
  fin_cases i <;> decide +kernel

/-- The 191 lower u factors are checked separately, including interval order. -/
theorem u_checks (j : Fin 191) :
    (F096FactoredData.uLowerNum j : ℤ) = (uFactor j).lo ∧
    (uFactor j).lo ≤ (uFactor j).hi := by
  fin_cases j <;> decide +kernel

end ImbalancedChen.F096FactoredBinding
