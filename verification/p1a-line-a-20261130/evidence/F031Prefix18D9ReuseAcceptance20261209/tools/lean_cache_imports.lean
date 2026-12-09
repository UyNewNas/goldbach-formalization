import Lean

/- Read compiled import headers only. This is a cache inventory utility;
   it neither checks proofs nor changes any project declaration. -/
def main (args : List String) : IO Unit := do
  let mut imports : Array String := #[]
  for arg in args do
    let (data, _region) ← Lean.readModuleData arg
    for item in data.imports do
      let name := item.module.toString
      if !imports.contains name then
        imports := imports.push name
  IO.println (Lean.toJson imports).compress
