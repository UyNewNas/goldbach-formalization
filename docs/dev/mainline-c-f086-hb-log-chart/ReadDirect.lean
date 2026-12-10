import Lean
open Lean
def main (args : List String) : IO UInt32 := do
  match args with
  | file :: names =>
    let (m, _region) ← readModuleData file
    for target in names do
      let some info := m.constants.find? (fun c => c.name.toString == target)
        | throw (IO.userError s!"missing {target}")
      let some proof := info.value? (allowOpaque := true)
        | throw (IO.userError s!"missing proof {target}")
      IO.println s!"DECL|{target}"
      for d in info.type.getUsedConstants do
        IO.println s!"DIRECT_EDGE|type|{target}|{d}"
      for d in proof.getUsedConstants do
        IO.println s!"DIRECT_EDGE|value|{target}|{d}"
    pure 0
  | _ => throw (IO.userError "file and target names required")
