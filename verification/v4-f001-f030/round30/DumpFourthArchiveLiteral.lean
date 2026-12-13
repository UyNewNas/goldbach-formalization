import ImbalancedChen.P1OriginalFourthArchiveWireSource

/-! Diagnostic only: read the transparent constructor expression already
stored in the imported archive object. No theorem or axiom is introduced.
Export literal blocks in left-to-right order with the recorded byte count. -/
open Lean Elab Command
open ImbalancedChen.P1HistoricalFifthOriginalByteLiteral

def dumpFourthLiteral (root : Expr) : IO Nat := do
  let h ← IO.FS.Handle.mk "FourthRows17LE.from-olean.bin" .write
  let mut todo := [root]
  let mut buffer := ByteArray.empty
  let mut total := 0
  while !todo.isEmpty do
    let e := todo.head!.consumeMData
    todo := todo.tail
    let f := e.getAppFn
    let args := e.getAppArgs
    if f.isConstOf ``ByteLiteral.empty && args.size == 0 then
      pure ()
    else if f.isConstOf ``ByteLiteral.node && args.size == 2 then
      todo := args[0]! :: args[1]! :: todo
    else if f.isConstOf ``ByteLiteral.block && args.size == 2 then
      let countExpr := args[0]!.consumeMData
      let .lit (.natVal count) := countExpr | throw (IO.userError s!"nonliteral block count: {repr countExpr}")
      let packedExpr := args[1]!.consumeMData
      let .lit (.natVal packed) := packedExpr | throw (IO.userError s!"nonliteral packed bytes: head={repr packedExpr.getAppFn}, args={packedExpr.getAppNumArgs}")
      if count == 0 || count > 256 then
        throw (IO.userError "invalid block length")
      let mut x := packed
      for _ in [:count] do
        buffer := buffer.push (UInt8.ofNat (x % 256))
        x := x / 256
      if x != 0 then
        throw (IO.userError "block overflow")
      total := total + count
      if buffer.size >= 1048576 then
        h.write buffer
        buffer := ByteArray.empty
    else
      throw (IO.userError "unexpected archive expression")
  h.write buffer
  h.flush
  return total

run_cmd do
  let env ← getEnv
  let some (.defnInfo info) :=
    env.find? ``ImbalancedChen.P1OriginalFourthArchiveWireSource.originalFourthLiteral
      | throwError "archive definition not found"
  let n ← dumpFourthLiteral info.value
  if n != 62885159 then
    throwError "unexpected embedded byte count: {n}"
  logInfo m!"embedded bytes: {n}"
