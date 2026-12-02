import ImbalancedChen.Part3InfinityZeroActualDenominatorFiber
import Lean

open ImbalancedChen.Part3.Gamma0ParabolicBottomRow20261025a
open ImbalancedChen.Part3.Gamma0ParabolicCosetRows20261025a
open ImbalancedChen.Part3.InfinityZeroArithmetic20261025a
open ImbalancedChen.Part3.InfinityZeroActualDenominatorFiber20261026a

#check gammaInfinity_left_relation_iff
#check periodic_seed_representative_independence
#check parabolicPrimitiveRowEquiv
#check zeroPairMatrix_entries
#check zeroDenominatorCosetEquiv

#print axioms periodic_seed_representative_independence
#print axioms parabolicPrimitiveRowEquiv
#print axioms zeroPairMatrix_entries
#print axioms zeroDenominatorCosetEquiv

-- The literal reindexing used by the existing actual zero-fiber Fourier proof.
example (N d : ℕ) [NeZero d] (hN : 0 < N) (f : ZeroDenominatorCosets N d → ℂ) :
    (∑' q, f q) = ∑' p : ZeroResidue N d × ℤ, f (zeroDenominatorCosetEquiv N hN d p) := by
  exact ((zeroDenominatorCosetEquiv N hN d).tsum_eq f).symm

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.Part3.Gamma0ParabolicBottomRow20261025a.periodic_seed_representative_independence,
    `ImbalancedChen.Part3.Gamma0ParabolicCosetRows20261025a.parabolicPrimitiveRowEquiv,
    `ImbalancedChen.Part3.InfinityZeroActualDenominatorFiber20261026a.zeroPairMatrix_entries,
    `ImbalancedChen.Part3.InfinityZeroActualDenominatorFiber20261026a.zeroDenominatorCosetEquiv]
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
  liftIO <| IO.FS.writeFile "zero_denominator_fiber_declaration_graph.json" (payload.pretty ++ "\n")
  logInfo m!"ZERO_DENOMINATOR_FIBER_DECLARATION_GRAPH_WRITTEN nodes={nodes.size}"
