import ImbalancedChen.Part3OriginalHeckeFourierKernel
import Lean

open Set ImbalancedChen.Part3
open OriginalHeckeFourierKernel20261112
open scoped FourierTransform

#print axioms OriginalHeckeFourierKernel20261112.kernel_D
#print axioms OriginalHeckeFourierKernel20261112.kernel_DD
#print axioms OriginalHeckeFourierKernel20261112.kernel_le
#print axioms OriginalHeckeFourierKernel20261112.Fourier_bounds

example {M A : ℝ} (hM : M ∈ Icc 0 A) (ξ : ℝ) :
    ‖𝓕 (kernel 2 0 M) ξ‖ ≤ Real.pi ∧
    (2 * Real.pi * |ξ|)^2 * ‖𝓕 (kernel 2 0 M) ξ‖ ≤
      ((2+2+A)^2+(2+6+2*A))*Real.pi := by
  simpa [fourierCost] using
    Fourier_bounds (k := 2) le_rfl (s := 0) ⟨le_rfl, zero_le_one⟩ hM ξ

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.Part3.OriginalHeckeFourierKernel20261112.kernel_D,
    `ImbalancedChen.Part3.OriginalHeckeFourierKernel20261112.kernel_DD,
    `ImbalancedChen.Part3.OriginalHeckeFourierKernel20261112.kernel_le,
    `ImbalancedChen.Part3.OriginalHeckeFourierKernel20261112.Fourier_bounds]
  let tracked (n : Name) :=
    (env.getModuleIdxFor? n).any fun i =>
      ((`ImbalancedChen).isPrefixOf env.header.moduleNames[i]! ||
       (`MathlibNt).isPrefixOf env.header.moduleNames[i]!)
  let nameList := fun (ns : Array Name) => Json.arr (ns.map (fun n => Json.str n.toString))
  let mut pending := roots
  let mut seen : Std.HashSet Name := {}
  let mut nodes : Array Json := #[]
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | throwError "Missing declaration {n}"
    let ts := ci.type.getUsedConstants
    let vs := (ci.value? true).map Expr.getUsedConstants |>.getD #[]
    let owner := (env.getModuleIdxFor? n).map (fun i => env.header.moduleNames[i]!) |>.getD env.header.mainModule
    nodes := nodes.push (Json.mkObj [("name", Json.str n.toString),
      ("module", Json.str owner.toString), ("type_constants", nameList ts),
      ("proof_value_constants", nameList vs)])
    for dep in ts ++ vs do
      if tracked dep && !seen.contains dep then pending := pending.push dep
  liftIO <| IO.FS.writeFile "hecke_fourier_kernel_graph.json" <|
    (Json.mkObj [("roots", nameList roots), ("nodes", Json.arr nodes)]).pretty ++ "\n"
  logInfo m!"HECKE_FOURIER_KERNEL_GRAPH_WRITTEN nodes={nodes.size}"
