import ImbalancedChen.P3BOriginalFull87CoprimeMeanCorrection
import Lean

set_option maxHeartbeats 6000000
set_option maxRecDepth 100000

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let expected : Array (String × String) := #[
    ("ImbalancedChen.P1HistoricalFifthOriginalByteLiteral.ByteLiteral.block", "ImbalancedChen.P1HistoricalFifthOriginalByteLiteral"),
    ("ImbalancedChen.P1HistoricalFifthOriginalByteLiteral.ByteLiteral", "ImbalancedChen.P1HistoricalFifthOriginalByteLiteral"),
    ("ImbalancedChen.P1HistoricalFifthOriginalByteLiteral.ByteLiteral.node", "ImbalancedChen.P1HistoricalFifthOriginalByteLiteral"),
    ("ImbalancedChen.P1HistoricalFifthOriginalByteLiteral.ByteLiteral.bytes", "ImbalancedChen.P1HistoricalFifthOriginalByteLiteral"),
    ("ImbalancedChen.P1HistoricalFifthOriginalByteLiteral.ByteLiteral.prependBytes", "ImbalancedChen.P1HistoricalFifthOriginalByteLiteral"),
    ("ImbalancedChen.P1HistoricalFifthOriginalByteLiteral.ByteLiteral.prependBytes._f", "ImbalancedChen.P1HistoricalFifthOriginalByteLiteral"),
    ("ImbalancedChen.P1HistoricalFifthOriginalByteLiteral.ByteLiteral.empty", "ImbalancedChen.P1HistoricalFifthOriginalByteLiteral"),
    ("ImbalancedChen.P1HistoricalFifthOriginalByteLiteral.ByteLiteral.prependBytes.match_1", "ImbalancedChen.P1HistoricalFifthOriginalByteLiteral"),
    ("ImbalancedChen.P1HistoricalFifthOriginalByteLiteral.ByteLiteral.casesOn", "ImbalancedChen.P1HistoricalFifthOriginalByteLiteral"),
    ("ImbalancedChen.P1HistoricalFifthOriginalByteLiteral.ByteLiteral.rec", "ImbalancedChen.P1HistoricalFifthOriginalByteLiteral"),
    ("ImbalancedChen.P1HistoricalFifthOriginalByteLiteral.ByteLiteral.below", "ImbalancedChen.P1HistoricalFifthOriginalByteLiteral"),
    ("ImbalancedChen.P1HistoricalFifthOriginalByteLiteral.ByteLiteral.brecOn", "ImbalancedChen.P1HistoricalFifthOriginalByteLiteral"),
    ("ImbalancedChen.P1HistoricalFifthOriginalByteLiteral.ByteLiteral.brecOn.go", "ImbalancedChen.P1HistoricalFifthOriginalByteLiteral"),
    ("ImbalancedChen.P5Z.OriginalFifthPhysicalRange.effectiveExponent_le_initial", "ImbalancedChen.P5OriginalFifthPhysicalRange"),
    ("ImbalancedChen.P5Z.OriginalFifthPhysicalRange.coarseExponent_le_initial", "ImbalancedChen.P5OriginalFifthPhysicalRange"),
    ("ImbalancedChen.P5Z.OriginalFifthPhysicalRange.rawLevel_le_initial", "ImbalancedChen.P5OriginalFifthPhysicalRange"),
    ("ImbalancedChen.P5Z.OriginalFifthPhysicalRange.validSelection_mono", "ImbalancedChen.P5OriginalFifthPhysicalRange"),
    ("ImbalancedChen.P1HistoricalFifthOriginalByteLiteral.ByteLiteral.byteLength", "ImbalancedChen.P1HistoricalFifthOriginalByteLiteral"),
    ("ImbalancedChen.P1HistoricalFifthOriginalByteLiteral.ByteLiteral.byteLength._f", "ImbalancedChen.P1HistoricalFifthOriginalByteLiteral"),
    ("ImbalancedChen.P1HistoricalFifthOriginalByteLiteral.ByteLiteral.byteLength.match_1", "ImbalancedChen.P1HistoricalFifthOriginalByteLiteral"),
    ("ImbalancedChen.P1HistoricalFifthOriginalByteLiteral.ByteLiteral.bytes_length", "ImbalancedChen.P1HistoricalFifthOriginalByteLiteral"),
    ("ImbalancedChen.P1HistoricalFifthOriginalByteLiteral.ByteLiteral.prependBytes_length", "ImbalancedChen.P1HistoricalFifthOriginalByteLiteral"),
    ("ImbalancedChen.P1HistoricalFifthCommonSourceData.sourceData", "ImbalancedChen.P1HistoricalFifthCommonSourceData"),
    ("ImbalancedChen.P1HistoricalFifthGlobalOwnerGate.licensedRows", "ImbalancedChen.P1HistoricalFifthGlobalOwnerGate"),
    ("ImbalancedChen.P1HistoricalFifthLicensedOwnerGate.licensedOwners", "ImbalancedChen.P1HistoricalFifthLicensedOwnerGate"),
    ("ImbalancedChen.P1OpaqueRowBoundary.sourceRow", "ImbalancedChen.P1OpaqueRowBoundary"),
    ("ImbalancedChen.P1HistoricalFifthIndexBridge.archiveRow", "ImbalancedChen.P1HistoricalFifthIndexBridge"),
    ("ImbalancedChen.P1HistoricalFifthIndexBridge.archiveRow._proof_2", "ImbalancedChen.P1HistoricalFifthIndexBridge"),
    ("ImbalancedChen.P1HistoricalFifthIndexBridge.archiveRow._proof_1", "ImbalancedChen.P1HistoricalFifthIndexBridge"),
    ("ImbalancedChen.P1HistoricalFifthIndexBridge.ArchiveIndex", "ImbalancedChen.P1HistoricalFifthIndexBridge"),
    ("ImbalancedChen.P1OriginalFifthAdoptedOwnerBank.adoptedOwners", "ImbalancedChen.P1OriginalFifthAdoptedOwnerBank"),
    ("ImbalancedChen.P1OriginalFifthAdoptedOwnerBank.decodedLabels", "ImbalancedChen.P1OriginalFifthAdoptedOwnerBank"),
    ("ImbalancedChen.P1HistoricalFifthLicensedOwnerGate.sourceOwnerRow", "ImbalancedChen.P1HistoricalFifthLicensedOwnerGate"),
    ("ImbalancedChen.P1HistoricalFifthGlobalOwnerGate.indexedLicensed", "ImbalancedChen.P1HistoricalFifthGlobalOwnerGate"),
    ("ImbalancedChen.P1HistoricalFifthIndexPartition.licensedIndices", "ImbalancedChen.P1HistoricalFifthIndexPartition"),
    ("ImbalancedChen.P1HistoricalFifthIndexPartition.archiveRow", "ImbalancedChen.P1HistoricalFifthIndexPartition"),
    ("ImbalancedChen.P1HistoricalFifthIndexPartition.baseGeometry", "ImbalancedChen.P1HistoricalFifthIndexPartition"),
    ("ImbalancedChen.P1HistoricalFifthIndexPartition.baseGeometry._proof_1", "ImbalancedChen.P1HistoricalFifthIndexPartition"),
    ("ImbalancedChen.P1HistoricalFifthIndexPartition.ArchiveIndex", "ImbalancedChen.P1HistoricalFifthIndexPartition"),
    ("ImbalancedChen.P1HistoricalFifthGlobalOwnerGate.globalOwners", "ImbalancedChen.P1HistoricalFifthGlobalOwnerGate")
  ]
  let mut roots : Array Json := #[]
  for (name, expectedModule) in expected do
    let n := (name.splitOn ".").foldl (fun acc part =>
      match part.toNat? with
      | some i => Name.num acc i
      | none => Name.str acc part) Name.anonymous
    let mut fields := [("name", Json.str name), ("expected_module", Json.str expectedModule)]
    if let some ci := env.find? n then
      let moduleName := match env.getModuleIdxFor? n with
        | some idx => env.header.moduleNames[idx]!
        | none => env.header.mainModule
      fields := fields ++ [
        ("status", Json.str "FOUND"),
        ("loaded_module", Json.str moduleName.toString),
        ("type", Json.str (reprStr ci.type)),
        ("value", Json.str (reprStr (ci.value? true))),
        ("type_constants", Json.arr (ci.type.getUsedConstants.map (fun d => Json.str d.toString))),
        ("value_constants", Json.arr (((ci.value? true).map Expr.getUsedConstants |>.getD #[]).map (fun d => Json.str d.toString)))]
    else fields := fields ++ [("status", Json.str "MISSING")]
    roots := roots.push (Json.mkObj fields)
  liftIO <| IO.FS.writeFile "declarations.json" ((Json.arr roots).compress ++ "\n")
  logInfo m!"F044_REACHABLE_DECLARATIONS: {roots.size}"
