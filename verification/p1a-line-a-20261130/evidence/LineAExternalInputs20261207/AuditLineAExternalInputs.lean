import AnalyticNumberTheory.PrimeDistribution.PrimeNumberTheorem
import MathlibNt.SieveTheory.Arithmetic.MertensTheorem
import MathlibNt.SieveTheory.Arithmetic.PrimeReciprocalLogScale
import MathlibNt.SieveTheory.LiLiuFouvryG9ProgressionDensityDimension
import MathlibNt.SieveTheory.LiLiuGoldbachB8FibreSieve
import MathlibNt.SieveTheory.LiLiuGoldbachB8RosserFactor
import MathlibNt.SieveTheory.LiLiuPrereqWFAnalytic
import MathlibNt.SieveTheory.LiLiuPrereqWFFundamentalLemma
import MathlibNt.SieveTheory.LiLiuPrereqWFSmallRosser
import MathlibNt.SieveTheory.LinearSieve.BoundaryIntegrals
import MathlibNt.SieveTheory.LinearSieve.BoundaryMass
import MathlibNt.SieveTheory.LinearSieve.JurkatRichert.JurkatRichert1965Section13HatSource
import MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiChenAdaptiveDepthAbsorption
import MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiContinuousLowerFactorSecondInterval
import MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiDensityBoundingSieveBridge
import MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma147JurkatRichertInterval
import MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLiteralAllDepthLowerRosserExact
import MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLowerSieveAmplitudeLimit
import MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiProposition118SourceIntegralDDE
import MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiUpperRosserAllDepth
import MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiUpperRosserBoundarySourceSuccLayer
import MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiUpperRosserDensityProducer
import MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiUpperSourcePTail
import MathlibNt.SieveTheory.Switching.SuzukiPrimeSums
import ImbalancedChen.P2OriginalCompactPrimitive2DSoundness
import ImbalancedChen.P2OriginalCompactPrimitive2DLeaf
import ImbalancedChen.ActualThirdOriginalCoupledRecurrence
import ImbalancedChen.ActualThirdOriginalLocalCurvature
import ImbalancedChen.ActualSieveGapTailBounds
import ImbalancedChen.FullPowerEulerNormalization
import ImbalancedChen.ActualRosserUpperGeneralLimit
import ImbalancedChen.ActualRosserCompactLimits
import ImbalancedChen.ActualExtendedThirdFunctionalConvergence
import ImbalancedChen.Part4ActualThirdTailBound
import Lean

open Lean Elab Command
run_cmd do
  let env ← getEnv
  let targetModules : List String := ["ImbalancedChen.P2OriginalCompactPrimitive2DSoundness", "ImbalancedChen.P2OriginalCompactPrimitive2DLeaf", "ImbalancedChen.ActualThirdOriginalCoupledRecurrence", "ImbalancedChen.ActualThirdOriginalLocalCurvature", "ImbalancedChen.ActualSieveGapTailBounds", "ImbalancedChen.FullPowerEulerNormalization", "ImbalancedChen.ActualRosserUpperGeneralLimit", "ImbalancedChen.ActualRosserCompactLimits", "ImbalancedChen.ActualExtendedThirdFunctionalConvergence", "ImbalancedChen.Part4ActualThirdTailBound"]
  let project := fun n : Name => n.toString.startsWith "ImbalancedChen." || n.toString.startsWith "_private.ImbalancedChen."
  let external := fun n : Name => n.toString.startsWith "MathlibNt." || n.toString.startsWith "AnalyticNumberTheory." || n.toString.startsWith "_private.MathlibNt." || n.toString.startsWith "_private.AnalyticNumberTheory."
  let modName := fun n : Name => match env.getModuleIdxFor? n with
    | some idx => env.header.moduleNames[idx]!.toString
    | none => ""
  let roots := env.constants.toList.filterMap fun (n, info) =>
    if project n && targetModules.contains (modName n) then
      match info with
      | .thmInfo _ => some n
      | .defnInfo _ => some n
      | .opaqueInfo _ => some n
      | _ => none
    else none
  let mut todo := roots.toArray
  let mut seen : NameSet := {}
  let mut exts : NameSet := {}
  let mut edges : Array Json := #[]
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some info := env.find? n | throwError "Missing {n}"
    let ts := info.type.getUsedConstants
    let vs := match info with
      | .thmInfo v => v.value.getUsedConstants
      | .defnInfo v => v.value.getUsedConstants
      | .opaqueInfo v => v.value.getUsedConstants
      | _ => #[]
    for c in ts ++ vs do
      if project c && !seen.contains c then todo := todo.push c
      if external c then exts := exts.insert c
    let te := ts.filter external
    let ve := vs.filter external
    if !te.isEmpty || !ve.isEmpty then
      edges := edges.push (Json.mkObj [("consumer",toJson n.toString),("consumer_module",toJson (modName n)),("type",toJson (te.map Name.toString)),("value",toJson (ve.map Name.toString))])
  let mut providers : Array Json := #[]
  let mut bad : Array String := #[]
  for n in exts.toList do
    let some info := env.find? n | throwError "Missing external {n}"
    let axs ← Lean.collectAxioms n
    let ok := axs.all fun a => a == `propext || a == `Classical.choice || a == `Quot.sound
    if !ok then bad := bad.push n.toString
    let kind := match info with
      | .thmInfo _ => "theorem"
      | .defnInfo _ => "definition"
      | .opaqueInfo _ => "opaque"
      | .axiomInfo _ => "axiom"
      | _ => "other"
    let type ← liftTermElabM <| Lean.Meta.ppExpr info.type
    providers := providers.push (Json.mkObj [("name",toJson n.toString),("module",toJson (modName n)),("kind",toJson kind),("type",toJson type.pretty),("axioms",toJson (axs.map Name.toString)),("foundations_only",toJson ok)])
  let report := Json.mkObj [("roots",toJson (roots.map Name.toString)),("project_node_count",toJson seen.toList.length),("direct_external_count",toJson providers.size),("nonstandard_axiom_providers",toJson bad),("providers",Json.arr providers),("edges",Json.arr edges)]
  liftIO <| IO.FS.writeFile "COMPILED_EXTERNAL_BOUNDARY.json" (report.compress ++ "\n")
  logInfo m!"EXTERNAL_BOUNDARY roots={roots.length} project={seen.toList.length} providers={providers.size} nonstandard={bad.size}"
