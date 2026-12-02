import ImbalancedChen.P4AOriginalSavedSixthArchive

/-! Audit the exact sixth archive byte stream directly from the loaded
definition. Intermediate chunk definitions may change the tree shape,
while the left-to-right block sequence fixes every byte. -/
open Lean Elab Command
open ImbalancedChen.P1HistoricalFifthOriginalByteLiteral

private def storedNat (expr : Expr) : Option Nat := do
  if let some n := Meta.getRawNatValue? expr then
    return n
  let_expr OfNat.ofNat ty literal inst := expr.consumeMData | none
  guard (ty.isConstOf ``Nat)
  let_expr instOfNatNat instLit := inst.consumeMData | none
  let n ← Meta.getRawNatValue? literal
  guard (Meta.getRawNatValue? instLit == some n)
  return n

elab "#verify_original_sixth_payload " path:str : command => do
  let raw ← IO.FS.readBinFile (System.FilePath.mk path.getString)
  unless raw.size == 55625280 do
    throwError "expected the frozen 55,625,280-byte NumPy array"
  let env := (← getEnv).setExporting false
  let some (.defnInfo actual) :=
    env.find? ``ImbalancedChen.P4AOriginalSavedSixthArchive.originalLiteral
    | throwError "archive value unavailable"
  let mut pending : Array Expr := #[actual.value]
  let mut total : Nat := 0
  let mut blocks : Nat := 0
  let mut chunks : Nat := 0
  while !pending.isEmpty do
    let expr := pending.back!.consumeMData
    pending := pending.pop
    let head := expr.getAppFn
    if head.isConstOf ``ByteLiteral.node then
      pending := pending.push expr.appArg!
      pending := pending.push expr.appFn!.appArg!
    else if head.isConstOf ``ByteLiteral.block then
      let some count := storedNat expr.appFn!.appArg! | throwError "unrecognized block length at byte {total}"
      let some packed := storedNat expr.appArg! | throwError "unrecognized block payload at byte {total}"
      unless 0 < count && count ≤ 256 && total + count ≤ raw.size do
        throwError "invalid block length {count} at byte {total}"
      let mut expected : Nat := 0
      for digit in [:count] do
        expected := 256 * expected + (raw.get! (total + count - 1 - digit)).toNat
      unless packed == expected do
        for digit in [:count] do
          let got : Nat := (packed / 256^digit) % 256
          let want : Nat := (raw.get! (total + digit)).toNat
          unless got == want do
            throwError "original sixth byte mismatch at offset {total + digit}: {got} vs {want}"
        throwError "noncanonical packed block at offset {total}"
      total := total + count
      blocks := blocks + 1
    else if head.isConstOf ``ByteLiteral.empty then
      pure ()
    else
      let .const name [] := expr | throwError "unexpected non-literal shape at byte {total}"
      let ns := toString name
      unless ns.startsWith "_private.ImbalancedChen.P4AOriginalSavedSixthArchive." do
        throwError "unexpected constant {name} at byte {total}"
      let some (.defnInfo chunk) := env.find? name | throwError "missing chunk {name}"
      unless chunk.type.isConstOf ``ByteLiteral do
        throwError "unexpected type of chunk {name}"
      pending := pending.push chunk.value
      chunks := chunks + 1
  unless total == raw.size do
    throwError "decoded {total} of {raw.size} source bytes"
  logInfo m!"SIXTH_ARCHIVE_EXACT_BYTE_STREAM: {total} bytes, {blocks} blocks, {chunks} chunk references"

#verify_original_sixth_payload "/workspace/blue-member-build/ImbalancedChen/provenance/OriginalSixthCells.npy"
