import ImbalancedChen.Part3OriginalPeterssonNormalization
import Lean

set_option maxRecDepth 100000
set_option maxHeartbeats 2500000

open UpperHalfPlane MeasureTheory
open scoped MatrixGroups UpperHalfPlane ComplexConjugate InnerProductSpace
open ImbalancedChen.Part3
open Gamma0ActualCuspsSourceOnly (cuspOneMatrix)
open Gamma0FiniteMeasureCarrier20261024z (gamma0Carrier)
open OriginalHolomorphicCuspFrames20261110
open OriginalHolomorphicPeterssonSpace20261112
open scoped OriginalHolomorphicPeterssonSpace20261112
open OriginalPeterssonPretrace20261112
open OriginalPeterssonNormalization20261112

#print axioms Gamma0QuotientContinuousFaithfulness20261202.quotient_ae_pullback_full
#print axioms Gamma0QuotientContinuousFaithfulness20261202.quotient_ae_continuous_pullback_eq
#print axioms Gamma0QuotientContinuousFaithfulness20261202.quotient_ae_eq_of_continuous_pullbacks
#print axioms OriginalHolomorphicFiniteDimension20261112.finite_forms
#print axioms OriginalHolomorphicPeterssonSpace20261112.section_injective
#print axioms OriginalHolomorphicPeterssonSpace20261112.inner_integral
#print axioms OriginalHolomorphicPeterssonSpace20261112.formsBasis
#print axioms OriginalHolomorphicPeterssonSpace20261112.basis_integral
#print axioms OriginalHolomorphicPeterssonSpace20261112.basis_complete
#print axioms OriginalPeterssonPretrace20261112.Rmap_apply
#print axioms OriginalPeterssonPretrace20261112.Rvector_evaluates
#print axioms OriginalPeterssonPretrace20261112.full_basis_product
#print axioms OriginalPeterssonPretrace20261112.Pvector_evaluates
#print axioms OriginalPeterssonPretrace20261112.coefficient_of_Pvector
#print axioms OriginalPeterssonNormalization20261112.raw_eq_scaled_R
#print axioms OriginalPeterssonNormalization20261112.normalized_P_coefficient

example (N : ℕ) [NeZero N] : FiniteDimensional ℂ (CuspForm (levelGroup N) 2) :=
  OriginalHolomorphicFiniteDimension20261112.finite_forms N 2

example (N : ℕ) [NeZero N] (i j : BasisIndex N 1) :
    (∫ w in gamma0Carrier N,
      petersson 2 (formsBasis N 1 i) (formsBasis N 1 j) w) =
      if i = j then 1 else 0 := by
  simpa using basis_integral N 1 i j

example (N j m n : ℕ) [NeZero N] (hm : 0 < m) (hn : 0 < n) :
    (((Real.sqrt m / Real.sqrt n)^(2*j+1) : ℝ) : ℂ) *
      raw N (NeZero.pos N) (j+1) cuspOneMatrix n (Pvector N (j+1) 1 m) =
      ((4*Real.pi*Real.Gamma (2*(j:ℝ)+1) : ℝ) : ℂ) *
        ∑ i, conj (frameR N (NeZero.pos N) (j+1) (formsBasis N (j+1) i) 1 m) *
          frameR N (NeZero.pos N) (j+1) (formsBasis N (j+1) i) cuspOneMatrix n :=
  normalized_P_coefficient N j 1 cuspOneMatrix hm hn

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.Part3.Gamma0QuotientContinuousFaithfulness20261202.quotient_ae_pullback_full,
    `ImbalancedChen.Part3.Gamma0QuotientContinuousFaithfulness20261202.quotient_ae_continuous_pullback_eq,
    `ImbalancedChen.Part3.Gamma0QuotientContinuousFaithfulness20261202.quotient_ae_eq_of_continuous_pullbacks,
    `ImbalancedChen.Part3.OriginalHolomorphicFiniteDimension20261112.finite_forms,
    `ImbalancedChen.Part3.OriginalHolomorphicPeterssonSpace20261112.section_injective,
    `ImbalancedChen.Part3.OriginalHolomorphicPeterssonSpace20261112.inner_integral,
    `ImbalancedChen.Part3.OriginalHolomorphicPeterssonSpace20261112.formsBasis,
    `ImbalancedChen.Part3.OriginalHolomorphicPeterssonSpace20261112.basis_integral,
    `ImbalancedChen.Part3.OriginalHolomorphicPeterssonSpace20261112.basis_complete,
    `ImbalancedChen.Part3.OriginalPeterssonPretrace20261112.Rmap_apply,
    `ImbalancedChen.Part3.OriginalPeterssonPretrace20261112.Rvector_evaluates,
    `ImbalancedChen.Part3.OriginalPeterssonPretrace20261112.full_basis_product,
    `ImbalancedChen.Part3.OriginalPeterssonPretrace20261112.Pvector_evaluates,
    `ImbalancedChen.Part3.OriginalPeterssonPretrace20261112.coefficient_of_Pvector,
    `ImbalancedChen.Part3.OriginalPeterssonNormalization20261112.raw_eq_scaled_R,
    `ImbalancedChen.Part3.OriginalPeterssonNormalization20261112.normalized_P_coefficient]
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
  liftIO <| IO.FS.writeFile "petersson_space_graph.json" <|
    (Json.mkObj [("roots", nameList roots), ("nodes", Json.arr nodes)]).pretty ++ "\n"
  logInfo m!"PETERSSON_SPACE_GRAPH_WRITTEN nodes={nodes.size}"
