import ImbalancedChen.Part3OriginalPositiveStripData
import Lean

open MeasureTheory
open ImbalancedChen.Part3.OriginalPositiveStripData20261112
open P3NativePeriod64SamplingSourceOnly (D4)
open P3Period64NativeReconstructionSourceOnly (spectralTest)

#print axioms ImbalancedChen.Part3.OriginalPositiveStripData20261112.div_support
#print axioms ImbalancedChen.Part3.OriginalPositiveStripData20261112.div_laplace_diff
#print axioms ImbalancedChen.Part3.OriginalPositiveStripData20261112.div_laplace_bounds
#print axioms ImbalancedChen.Part3.OriginalPositiveStripData20261112.div_wave_Ioi
#print axioms ImbalancedChen.Part3.OriginalPositiveStripData20261112.div_wave_integrable

example (ell : D4 → ℤ) {Y : ℝ} (hY : 0 < Y) (v : ℂ) :
    laplace (fun q : ℝ => spectralTest ell Y q / (q : ℂ)) v =
      ∫ q in Set.Ioi (0 : ℝ), (spectralTest ell Y q / (q : ℂ)) * Complex.exp (Complex.I * q * v) :=
  div_wave_Ioi ell hY v

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.Part3.OriginalPositiveStripData20261112.div_support,
    `ImbalancedChen.Part3.OriginalPositiveStripData20261112.div_laplace_diff,
    `ImbalancedChen.Part3.OriginalPositiveStripData20261112.div_laplace_bounds,
    `ImbalancedChen.Part3.OriginalPositiveStripData20261112.div_wave_Ioi,
    `ImbalancedChen.Part3.OriginalPositiveStripData20261112.div_wave_integrable]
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
  liftIO <| IO.FS.writeFile "original_positive_strip_data_graph.json" <|
    (Json.mkObj [("roots", nameList roots), ("nodes", Json.arr nodes)]).pretty ++ "\n"
  logInfo m!"ORIGINAL_POSITIVE_STRIP_DATA_GRAPH_WRITTEN nodes={nodes.size}"
