import ImbalancedChen.P3BM001ActualSquareE2W4PacketMass
import Lean

set_option pp.proofs false

#check @ImbalancedChen.Part3.M001.f041_existsUnique_smooth_coprime_divisor
#check @ImbalancedChen.Part3.M001.f041ActualCoprimePacketBeta_mass_eq_fibre
#check @ImbalancedChen.Part3.M001.f041ActualBeta_coprime_packet_mass_partition
#check @ImbalancedChen.Part3.M001.f041ActualCoprimePacketBeta_total_mass
#check @ImbalancedChen.Part3.M001.f041ActualCoprimePacketBeta_eq_zero_of_not_mem
#print ImbalancedChen.Part3.M001.f041ActualCoprimePacketBeta
#print axioms ImbalancedChen.Part3.M001.f041_existsUnique_smooth_coprime_divisor
#print axioms ImbalancedChen.Part3.M001.f041SignedDyadicBetaCarrier_subset
#print axioms ImbalancedChen.Part3.M001.f041ActualCoprimePacketBeta_mass_eq_fibre
#print axioms ImbalancedChen.Part3.M001.f041ActualBeta_coprime_packet_mass_partition
#print axioms ImbalancedChen.Part3.M001.f041ActualCoprimePacketBeta_total_mass
#print axioms ImbalancedChen.Part3.M001.f041ActualCoprimePacketBeta_eq_zero_of_not_mem

open ImbalancedChen.Part3 ImbalancedChen.Part3.M001
open scoped BigOperators

/- The literal signed/dyadic/level-coprime carrier is consumed directly.
This verification example adds no duplicate project theorem. -/
example
    (a : MediumAtom) (k S : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ)
    (p₁ : ℕ × ℕ) (t : ZMod (f041FourierPeriod a)) (H : ℝ)
    (p : F041W4Block) (Y Z : ℝ) (k₂ k₃ : ℤ) (negative : Bool)
    (ha : a.residue ≠ 0) :
    let T := f041SignedDyadicBetaCarrier a k S i y H p Y Z negative
    (∑ ν ∈ f041CoprimePacketIndices a T,
      ∑ q ∈ f041CoprimePacketQuotientCarrier a T ν,
        ‖f041ActualCoprimePacketBeta a k S i y p₁ t H p T ν Y Z k₂ k₃ q‖ ^ 2) =
      ∑ q ∈ T, ‖f041ActualBeta a k S i y p₁ t H p q‖ ^ 2 := by
  dsimp only
  exact f041ActualCoprimePacketBeta_total_mass a k S i y p₁ t H p
    (f041SignedDyadicBetaCarrier a k S i y H p Y Z negative) Y Z k₂ k₃ ha
    (f041SignedDyadicBetaCarrier_subset a k S i y H p Y Z negative)

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.Part3.M001.f041ActualCoprimePacketBeta_total_mass,
    `ImbalancedChen.Part3.M001.f041ActualCoprimePacketBeta_eq_zero_of_not_mem,
    `ImbalancedChen.Part3.M001.f041SignedDyadicBetaCarrier_subset]
  let projectName := fun n : Name =>
    (`ImbalancedChen).isPrefixOf n || n.toString.startsWith "_private.ImbalancedChen."
  let namesJson := fun ns : Array Name => Json.arr (ns.map (fun n => Json.str n.toString))
  let mut pending := roots
  let mut seen : Std.HashSet Name := {}
  let mut nodes : Array Json := #[]
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | throwError "Missing dependency {n}"
    let ts := ci.type.getUsedConstants
    let vs := (ci.value? true).map Expr.getUsedConstants |>.getD #[]
    let moduleName := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx]!
      | none => env.header.mainModule
    nodes := nodes.push (Json.mkObj [
      ("name", Json.str n.toString),
      ("module", Json.str moduleName.toString),
      ("type_constants", namesJson ts),
      ("proof_value_constants", namesJson vs),
      ("has_value", Json.bool (ci.value? true).isSome)])
    for d in ts ++ vs do
      if projectName d && !seen.contains d then pending := pending.push d
  let payload := Json.mkObj [
    ("roots", namesJson roots),
    ("scope", Json.str "Project declarations recursively expanded with separate type and proof-value edges; external declarations remain recorded boundary leaves. Imported mathematical suppliers are reused, not claimed freshly replayed."),
    ("nodes", Json.arr nodes)]
  liftIO <| IO.FS.writeFile "packet_declaration_graph.json" (payload.pretty ++ "\n")
  logInfo m!"PACKET_DECLARATION_GRAPH_WRITTEN nodes={nodes.size}"
