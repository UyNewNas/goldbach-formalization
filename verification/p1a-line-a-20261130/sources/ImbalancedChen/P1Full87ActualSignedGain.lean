import ImbalancedChen.P1Full87ActualEighthKernel
import ImbalancedChen.P4AActualSixthFrozenEighthAdmission
import ImbalancedChen.FirstExitAdmittedFrontierTuples
import ImbalancedChen.ActualPrimeBoxInitialSavingIntegral
import ImbalancedChen.P2OriginalAscendingEighthCapDictionary
import ImbalancedChen.P4AOriginalVariableFifthPhysicalLedger

/-! Exact signed rank-eight saving on the actual byte-bound sixth
policy. Reuses native signed polynomial, admitted tuple and ordinary
residual identities; no sign of a finite residual difference is assumed. -/
namespace ImbalancedChen.P1Full87ActualSignedGain
noncomputable section
open scoped Classical BigOperators
open VariableEnvelope
open P5OriginalCommonRefinedConstructor (OriginalData)
open P1HistoricalFifthFiniteFallbackLaterPreservation
open P1HistoricalFifthFiniteFallbackLateLedger (policy5)
open P1HistoricalFifthFiniteFallbackPolicy (point)
open P1SavedSixthFirstKeyBinding (actualSaved)
open P1Full87ActualFiniteEighth
open P1Full87ActualEighthKernel
open P4AOriginalFull87SourceDictionary (Cell Source comparison)
open P4AOriginalFull87StrictActionTrim (trim trim_subset_source trim_subset_core)
open P4AOriginalFull87HistoryCore (width width_pos oldHistory)
open P4AOriginalFull87FiniteEighthCap (finiteCap)
open P4AOriginalVariableFifthPhysicalLedger (raw)

abbrev actualParent (d : OriginalData) (m N : ℕ) (f : Bool) (h : List ℕ) :=
  complete6 actualSaved d m (N:ℝ) f (rosserAncestor 6 h)

def nextExponent (r n : ℕ) (d : OriginalData) (m N : ℕ) (f : Bool) (h : List ℕ) : ℝ :=
  match selectedCap (width r) n N h with
  | none => actualParent d m N f h
  | some a => (a:ℝ)

private theorem selected_ancestor (r n : ℕ) (N : ℝ) (h : List ℕ) (hl : 8 ≤ h.length) :
    selectedCap (width r) n N (rosserAncestor 8 h) =
      selectedCap (width r) n N h := by
  have h8 : 8 ≤ (rosserAncestor 8 h).length := by simp [min_eq_left hl]
  simp only [selectedCap,ownerAtPrefix,if_pos h8,if_pos hl,point,
    rosserAncestor_nested 8 8 le_rfl]

theorem next_refreeze_eq_policy (r n : ℕ) (d : OriginalData) (m N : ℕ) (f : Bool) :
    firstExitDepthSplicePolicy 8 (parent6 d m N f)
      (frozenParityRosserPolicy false 8 (fun h => (N:ℝ)^nextExponent r n d m N f h)) =
        policy (width r) n d m N f := by
  funext b h
  by_cases h8 : h.length ≤ 8
  · simp only [policy,firstExitDepthSplicePolicy,if_pos h8]
  · have h6 : ¬h.length ≤ 6 := by omega
    simp only [policy,firstExitDepthSplicePolicy,if_neg h8,frozenParityRosserPolicy,
      ancestorFrozenPolicy,nextExponent,selected_ancestor r n N h (by omega)]
    cases selectedCap (width r) n (N:ℝ) h with
    | some a => rfl
    | none =>
      simp only [actualParent,rosserAncestor_nested 6 8 (by decide),
        parent6,completePolicy6,splice6,firstExitDepthSplicePolicy,if_neg h6,
        frozenParityRosserPolicy,ancestorFrozenPolicy]

theorem parent_refreeze_eq_sixth (d : OriginalData) (m N : ℕ) (f : Bool) :
    firstExitDepthSplicePolicy 8 (parent6 d m N f)
      (frozenParityRosserPolicy false 8 (fun h => (N:ℝ)^actualParent d m N f h)) =
        parent6 d m N f := by
  unfold actualParent parent6 completePolicy6 splice6
  rw [frozenParityRosserPolicy_nested false 6 8 (by decide)
    (fun h => (N:ℝ)^complete6 actualSaved d m N f h)]
  exact firstExitDepthSplicePolicy_absorb_later 6 8 (by decide) _ _

/-- The physical word is the same processing-order tuple in reverse. -/
abbrev pre (p : Fin 8 → ℕ) := (List.ofFn p).reverse
abbrev weight (p : ℕ) : ℝ := 1 / ((p:ℝ)-1)

def admitted (d : OriginalData) (m N cap : ℕ) (f : Bool) (z : ℝ) :=
  firstExitAdmittedTuples 8 (parent6 d m N f) (roughPrimeUniverse N cap 0 z)

def tupleResidual (r n : ℕ) (d : OriginalData) (m N cap : ℕ) (f : Bool)
    (p : Fin 8 → ℕ) : ℝ :=
  actualPrimeTupleInitialSaving N cap (actualParent d m N f (pre p))
    (nextExponent r n d m N f (pre p)) p

/-- The required source comparison is precisely the already proved
uniform actual-parent mesh condition; no admission or density premise. -/
def HistoryOnTrim (r : ℕ) (d : OriginalData) (m N : ℕ) : Prop :=
  ∀ (h : List ℕ), h.length = 8 → (∀ p ∈ h, 0 < p) → ∀ c : Cell,
    primeHistoryLogCoordinates (N:ℝ) 8 h ∈ trim c (width r) →
    (∀ f : Bool, actualParent d m N f h ≤ comparison c (primeHistoryLogCoordinates (N:ℝ) 8 h)) ∧
    (∀ j : Fin 4, oldHistory (primeHistoryLogCoordinates (N:ℝ) 8 h) j <
      P5OriginalCommonRefinedConstructor.originalSeed d N (rosserAncestor 4 h))

theorem exists_history_on_trim (r : ℕ) :
    ∃ e0 : ℝ, 0 < e0 ∧ ∀ e : ℚ, 0 < (e:ℝ) → (e:ℝ) < e0 →
      ∀ chi : ℝ, 0 < chi → chi ≤ (e:ℝ)/10 →
      ∃ m0 : ℕ, ∀ d : OriginalData, d.e = e → d.chi = chi →
        m0 ≤ d.m → d.omega ≤ 1/100 → ∀ m N : ℕ, 1 < (N:ℝ) →
          HistoryOnTrim r d m N := by
  obtain ⟨e0,he0,H⟩ := P1Full87ActualParentMesh.exists_actual_parent_mesh (width r) (width_pos r)
  refine ⟨e0,he0,?_⟩
  intro e he he' chi hchi hchie
  obtain ⟨m0,hm0⟩ := H e he he' chi hchi hchie
  refine ⟨m0,?_⟩
  intro d hde hdc hdm hom m N hN h hl hp c ht
  exact hm0 d hde hdc hdm hom m N hN h hl hp c
    (trim_subset_source c (width_pos r) ht) (trim_subset_core c (width r) ht)

/-- The exact original OLD minus NEW saving, including possibly negative
finite residual terms. The genuine sixth frontier supplies all
multiplicities and old prefix admission. -/
theorem raw_difference_eq_admitted
    (r n : ℕ) (d : OriginalData) (m N cap : ℕ) (f : Bool) (z : ℝ)
    (hn : 4 * width n < width r) (hN : 1 < (N : ℝ)) (hh : HistoryOnTrim r d m N) :
    (raw (parent6 d m N f) N cap 0 z -
      raw (policy (width r) n d m N f) N cap 0 z) * Real.log (N:ℝ) / singularSeries N =
      ∑ p ∈ admitted d m N cap f z, (∏ i, weight (p i)) * tupleResidual r n d m N cap f p := by
  let S := parent6 d m N f
  let Q := fun h => (N : ℝ) ^ actualParent d m N f h
  let M := fun h => (N : ℝ) ^ nextExponent r n d m N f h
  let carrier := roughPrimeUniverse N cap 0 z
  have hold (s) (hs : s ∈ firstExitDepthFrontier 8 S weight [] true 1 carrier) :
      ordinaryRosserPrefixAdmissible false (Q s.selectedPrefix) s.selectedPrefix :=
    P4AActualSixthFrozenEighthAdmission.actual_rank_eight_admissible
      (policy5 d m N f)
      (fun h => (N : ℝ) ^ complete6 actualSaved d m N f h)
      N cap 0 z weight s hs
  have hnew (s) (hs : s ∈ firstExitDepthFrontier 8 S weight [] true 1 carrier) :
      ordinaryRosserPrefixAdmissible false (M s.selectedPrefix) s.selectedPrefix := by
    apply ordinaryRosserPrefixAdmissible_mono false _ _ (hold s hs)
    apply Real.rpow_le_rpow_of_exponent_le hN.le
    change actualParent d m N f s.selectedPrefix ≤ nextExponent r n d m N f s.selectedPrefix
    cases ha : selectedCap (width r) n (N : ℝ) s.selectedPrefix with
    | none => simp [nextExponent, ha]
    | some a =>
      obtain ⟨c, _, ht, hval⟩ := selectedCap_some_spec ha
      have hl := firstExitDepthFrontier_selected_length 8 S weight [] carrier true 1 (by simp) s hs
      rw [show point (N:ℝ) 8 s.selectedPrefix = primeHistoryLogCoordinates (N:ℝ) 8 s.selectedPrefix by
        simp only [point,rosserAncestor_self_of_length 8 _ hl]] at ht hval
      have hsub := mem_firstExitDepthFrontier_selected_reverse_sublist 8 S weight carrier s hs
      have hpos : ∀ p ∈ s.selectedPrefix, 0 < p := fun p hp =>
        (mem_roughPrimeUniverse_prime (hsub.subset (List.mem_reverse.mpr hp))).pos
      have h := actual_kernel_transport r n hn d m N f _ hl c ht
        ((hh _ hl hpos c ht).1 f) (hh _ hl hpos c ht).2
      simpa only [nextExponent,ha,hval] using h.2.2.1.trans h.2.2.2.1.le
  have hx := firstExitRetainedPolynomial_frozenParity_splice_sub_eq_density_sum
    false 8 (by decide) S M Q N cap z hnew hold
  change firstExitRetainedPolynomial
      (firstExitDepthSplicePolicy 8 S (frozenParityRosserPolicy false 8 Q)) _ _ _ _ _ -
      firstExitRetainedPolynomial
      (firstExitDepthSplicePolicy 8 S (frozenParityRosserPolicy false 8 M)) _ _ _ _ _ = _ at hx
  dsimp only [S,Q,M] at hx
  have hEven : ∀ pre, parent6 d m N f true pre = true :=
    splice6_even d m N f (complete6 actualSaved d m N f)
  rw [parent_refreeze_eq_sixth, next_refreeze_eq_policy,
    UpperPolicyFiniteBridge.firstExitRetainedPolynomial_eq_fixedRoughDensity_of_even_retained _
      hEven N cap 0 z,
    UpperPolicyFiniteBridge.firstExitRetainedPolynomial_eq_fixedRoughDensity_of_even_retained _
      (policy_even (width r) n d m N f) N cap 0 z] at hx
  change raw _ N cap 0 z - raw _ N cap 0 z = _ at hx
  rw [hx]
  let states := firstExitDepthFrontier 8 S weight [] true 1 carrier
  let g := fun s : FirstExitDepthState ℕ =>
    actualFrozenFrontierDensityTerm false N cap Q s.selectedPrefix -
      actualFrozenFrontierDensityTerm false N cap M s.selectedPrefix
  have hscale (l : List (FirstExitDepthState ℕ)) :
      (l.map g).sum * Real.log (N : ℝ) / singularSeries N =
        (l.map (fun s => g s * Real.log (N : ℝ) / singularSeries N)).sum := by
    induction l with
    | nil => simp
    | cons s l ih => simp only [List.map_cons,List.sum_cons,add_mul,add_div,ih]
  change (states.map g).sum * _ / _ = _
  rw [hscale]
  change _ = ∑ p ∈ firstExitAdmittedTuples 8 S carrier,
    (∏ i, 1 / ((p i : ℝ) - 1)) * tupleResidual r n d m N cap f p
  rw [← firstExitRootFrontier_weighted_sum_eq_admitted_tuple_sum 8 S weight carrier
    (roughPrimeUniverse_nodup N cap 0 z) (tupleResidual r n d m N cap f)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro s hs
  have hl := firstExitDepthFrontier_selected_length 8 S weight [] carrier true 1 (by simp) s hs
  have hpre : pre (primeHistoryTuple 8 s.selectedPrefix) = s.selectedPrefix :=
    primeHistoryTuple_reverse_ofFn hl
  dsimp only [g]
  rw [P2OriginalAscendingEighthCapDictionary.actual_rank_eight_difference N cap Q M _ hl]
  simp only [P2OriginalAscendingEighthCapDictionary.actualEighthResidualDifference,tupleResidual,
    actualPrimeTupleInitialSaving,hpre,primeHistoryTuple_last (k := 7) hl,
    primeHistoryTuple_prod hl,Q,M,weight]
  ring

/-- Actual tuple contribution vanishes exactly on omitted histories,
without a sign assumption or boundary count. -/
theorem tupleResidual_off (r n : ℕ) (d : OriginalData) (m N cap : ℕ) (f : Bool)
    (p : Fin 8 → ℕ) (ho : ∀ c : Cell,
      primeHistoryLogCoordinates (N:ℝ) 8 (pre p) ∉ trim c (width r)) :
    tupleResidual r n d m N cap f p = 0 := by
  have hl : (pre p).length = 8 := by simp [pre]
  have hnone : selectedCap (width r) n (N:ℝ) (pre p) = none := by
    cases ha : selectedCap (width r) n (N:ℝ) (pre p) with
    | none => rfl
    | some a =>
      obtain ⟨c,_,ht,_⟩ := selectedCap_some_spec ha
      rw [show point (N:ℝ) 8 (pre p) = primeHistoryLogCoordinates (N:ℝ) 8 (pre p) by
        simp only [point,rosserAncestor_self_of_length 8 _ hl]] at ht
      exact False.elim (ho c ht)
  simp only [tupleResidual,nextExponent,hnone,actualPrimeTupleInitialSaving,
    sub_self,zero_mul,zero_div]

end
end ImbalancedChen.P1Full87ActualSignedGain

