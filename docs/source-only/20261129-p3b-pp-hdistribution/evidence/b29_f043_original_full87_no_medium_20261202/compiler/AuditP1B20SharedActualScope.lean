import ImbalancedChen.Part3DistributionTargets
import ImbalancedChen.TotientReciprocalBudget
import Lean

set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

open Lean Elab Command

run_cmd do
  let input ← liftIO <| IO.FS.readFile "p1_b20_shared_actual_scope.tsv"
  let env := (← getEnv).setExporting false
  let readName (s : String) := (s.splitOn ".").foldl (fun (parentName : Name) component =>
    match component.toNat? with
    | some n => Name.num parentName n
    | none => Name.str parentName component) Name.anonymous
  let mut count : Nat := 0
  for row in input.splitOn "\n" do
    if row.isEmpty then continue
    let [expected, text] := row.splitOn "\t" | throwError "Malformed scope row: {row}"
    let name := readName text
    let some info := env.find? name | throwError "Missing scoped name {name} from {expected}"
    let some idx := env.getModuleIdxFor? name | throwError "Missing defining module for {name}"
    let found := env.header.moduleNames[idx]!.toString
    if found != expected then throwError "{name} declares in {found}, expected {expected}"
    let fields := ["WARM_EXPR", found, text, (Json.str (reprStr info.type)).compress,
      (Json.str (reprStr (info.value? true))).compress]
    liftIO <| IO.println (String.intercalate "\t" fields)
    count := count + 1
  logInfo m!"FULL87_B20_SHARED_ACTUAL_SCOPE_WRITTEN names={count}"
