import ImbalancedChen.Part3NativeCuspScatteringRowArithmetic
import Lean

#print axioms ImbalancedChen.Part3.NativeCuspScatteringRowArithmetic20261027.framedRow_primitive_action_iff
#print axioms ImbalancedChen.Part3.NativeCuspScatteringRowArithmetic20261027.framedRow_bezout
#print axioms ImbalancedChen.Part3.NativeCuspScatteringRowArithmetic20261027.framedRow_zero_unit
#print axioms ImbalancedChen.Part3.NativeCuspScatteringRowArithmetic20261027.framedRow_shift_iff
#print axioms ImbalancedChen.Part3.NativeCuspScatteringRowArithmetic20261027.mem_residueBlock
#print axioms ImbalancedChen.Part3.NativeCuspScatteringRowArithmetic20261027.residueBlock_card_le

namespace ImbalancedChen.Part3
open Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups
open NativeCuspScatteringRowArithmetic20261027 NativeAllCuspEisenstein20261026b
open PrimitiveRealEisensteinAutomorphy PrimitiveEisensteinParameterAnalytic
open Gamma0GeneralCuspWidth20261025a

example (N : ℕ) (g h : SL(2, ℤ)) (v : PrimitivePair) :
    framedRow N g h (v.val 0) (v.val 1) ↔ allowedRow N g ((primitivePairEquiv h).symm v) := by
  simpa only [Equiv.apply_symm_apply] using
    framedRow_primitive_action_iff N g h ((primitivePairEquiv h).symm v)

example (N : ℕ) (hN : 0 < N) (g h : SL(2, ℤ)) (c d : ℕ) (k : ℤ)
    (hd : d ∈ residueBlock N g h c) :
    framedRow N g h (c : ℤ) ((d : ℤ) + (c : ℤ) * (cuspWidth N h : ℤ) * k) :=
  (framedRow_shift_iff N hN g h c d k).mpr ((mem_residueBlock N g h c d).mp hd).2

end ImbalancedChen.Part3

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.Part3.NativeCuspScatteringRowArithmetic20261027.framedRow_primitive_action_iff,
    `ImbalancedChen.Part3.NativeCuspScatteringRowArithmetic20261027.framedRow_bezout,
    `ImbalancedChen.Part3.NativeCuspScatteringRowArithmetic20261027.framedRow_zero_unit,
    `ImbalancedChen.Part3.NativeCuspScatteringRowArithmetic20261027.framedRow_shift_iff,
    `ImbalancedChen.Part3.NativeCuspScatteringRowArithmetic20261027.mem_residueBlock,
    `ImbalancedChen.Part3.NativeCuspScatteringRowArithmetic20261027.residueBlock_card_le]
  let namesJson := fun ns : Array Name => Json.arr (ns.map (fun n => Json.str n.toString))
  let mut pending := roots
  let mut seen : Std.HashSet Name := {}
  let mut nodes : Array Json := #[]
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | throwError "Missing dependency {n}"
    let typeConstants := ci.type.getUsedConstants
    let valueConstants := (ci.value? true).map Expr.getUsedConstants |>.getD #[]
    let moduleName := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx]!
      | none => env.header.mainModule
    nodes := nodes.push (Json.mkObj [
      ("name", Json.str n.toString),
      ("module", Json.str moduleName.toString),
      ("type_constants", namesJson typeConstants),
      ("proof_value_constants", namesJson valueConstants),
      ("has_value", Json.bool (ci.value? true).isSome)])
    for d in typeConstants ++ valueConstants do
      let supplierModule := (env.getModuleIdxFor? d).map (fun idx => env.header.moduleNames[idx]!)
      if supplierModule.any (fun m => (`ImbalancedChen).isPrefixOf m) && !seen.contains d then
        pending := pending.push d
  let payload := Json.mkObj [("roots", namesJson roots), ("nodes", Json.arr nodes)]
  liftIO <| IO.FS.writeFile "scattering_row_arithmetic_declaration_graph.json" (payload.pretty ++ "\n")
  logInfo m!"SCATTERING_ROW_ARITHMETIC_DECLARATION_GRAPH_WRITTEN nodes={nodes.size}"
