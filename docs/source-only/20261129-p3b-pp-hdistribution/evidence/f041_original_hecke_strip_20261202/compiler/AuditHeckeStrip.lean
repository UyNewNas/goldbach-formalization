import ImbalancedChen.Part3OriginalHeckeStripPairing
import Lean

set_option maxRecDepth 100000
set_option maxHeartbeats 2500000

open UpperHalfPlane MeasureTheory
open scoped UpperHalfPlane
open ImbalancedChen.Part3
open Gamma0FiniteMeasureCarrier20261024z (gamma0Carrier)
open Gamma0ActualParabolicUnfolding20261025a (parabolicTraceComplex)
open OriginalHolomorphicPeterssonSpace20261112
open OriginalHeckeStripPairing20261112

#print axioms q_norm
#print axioms q_conjugate
#print axioms q_translate
#print axioms planar_L1
#print axioms unfolded


example (N : ℕ) [NeZero N] (f : Forms N 1) {m : ℕ} (hm : 0 < m)
    {s : ℝ} (hs : 0 < s) :
    (∫ w in gamma0Carrier N, parabolicTraceComplex N (weightSeed f m s) w) =
      ((1 / (4 * Real.pi * m)) ^ (s + 1) * Real.Gamma (s + 1) : ℝ) *
        (qExpansion 1 f).coeff m := by
  have h := unfolded N 1 Nat.one_pos f hm hs
  have hex : 2 * (↑(1 : ℕ) : ℝ) + s - 1 = s + 1 := by push_cast; ring
  simpa only [heckeMass, hex] using h

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.Part3.OriginalHeckeStripPairing20261112.q_norm,
    `ImbalancedChen.Part3.OriginalHeckeStripPairing20261112.q_conjugate,
    `ImbalancedChen.Part3.OriginalHeckeStripPairing20261112.q_translate,
    `ImbalancedChen.Part3.OriginalHeckeStripPairing20261112.planar_L1,
    `ImbalancedChen.Part3.OriginalHeckeStripPairing20261112.unfolded]
  let tracked (n : Name) :=
    (env.getModuleIdxFor? n).any fun i =>
      (`ImbalancedChen).isPrefixOf env.header.moduleNames[i]!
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
  liftIO <| IO.FS.writeFile "hecke_strip_graph.json" <|
    (Json.mkObj [("roots", nameList roots), ("nodes", Json.arr nodes)]).pretty ++ "\n"
  logInfo m!"HECKE_STRIP_GRAPH_WRITTEN nodes={nodes.size}"
