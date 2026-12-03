import ImbalancedChen.P3BAll16WholeCellPP
import ImbalancedChen.Part3ActualWResidualCompletion

/-!
The exact computed selected-mask and W occurrence assignments for the
original ALL16 whole-cell signed PP source, recovered from the C source
checkpoint. The arithmetic source does not choose its own groups.
-/

noncomputable section
open Classical
open scoped BigOperators
open ImbalancedChen


namespace ImbalancedChen.P5Z.SelectedRealEndpointSupport

open U11Integral U1011OriginalSixteenPolicyBank

def front : List (Fin 4) := [0, 1, 2, 3]

def selectedFront (p : Policy) : List (Fin 4) := front.filter (fun i => decide (Selected p i))

def remainderFront (p : Policy) : List (Fin 4) :=
  front.filter (fun i => decide (¬Selected p i))

theorem front_partition (p : Policy) : (selectedFront p ++ remainderFront p).Perm front := by
  simpa [selectedFront, remainderFront] using
    List.filter_append_perm (fun i : Fin 4 => decide (Selected p i)) front

def wholeLabels (r : ℕ) : List (Fin 4 ⊕ Fin r) := front.map Sum.inl ++ (List.finRange r).map Sum.inr

def remainingLabels (p : Policy) (r : ℕ) : List (Fin 4 ⊕ Fin r) :=
  (remainderFront p).map Sum.inl ++ (List.finRange r).map Sum.inr

def exponent {r : ℕ} (u : Fin 4 → ℝ) (v : Fin r → ℝ) : Fin 4 ⊕ Fin r → ℝ := Sum.elim u v

end ImbalancedChen.P5Z.SelectedRealEndpointSupport

namespace ImbalancedChen.P5Z.SelectedRealWholeAtomGroups

open U11Integral U1011OriginalSixteenPolicyBank SelectedRealEndpointSupport

def selectedLabels (p : Policy) (r : ℕ) : List (Fin 4 ⊕ Fin r) := (selectedFront p).map Sum.inl

def weight {r : ℕ} (N : ℕ) (u : Fin 4 → ℝ) (v : Fin r → ℝ) (i : Fin 4 ⊕ Fin r) : ℝ :=
  (N : ℝ) ^ exponent u v i

def middleEndpoint (N : ℕ) (p : Policy) (u : Fin 4 → ℝ) : ℝ := (N : ℝ) ^ selectedMass p u

def groups {r : ℕ} (N : ℕ) (p : Policy) (u : Fin 4 → ℝ) (v : Fin r → ℝ) (level A : ℝ) :
    List (Fin 4 ⊕ Fin r) × List (Fin 4 ⊕ Fin r) × List (Fin 4 ⊕ Fin r) :=
  if 1 ≤ (N : ℝ) ^ level / (A * middleEndpoint N p u) then
    let ac := actualTwoCapacityGreedy (weight N u v) A (remainingLabels p r)
    (ac.1, selectedLabels p r, ac.2)
  else
    let ab := actualTwoCapacityGreedy (weight N u v) A (wholeLabels r)
    (ab.1, ab.2, [])

theorem selected_remaining_partition (p : Policy) (r : ℕ) :
    (selectedLabels p r ++ remainingLabels p r).Perm (wholeLabels r) := by
  have h := ((front_partition p).map (Sum.inl : Fin 4 → Fin 4 ⊕ Fin r)).append_right
    ((List.finRange r).map Sum.inr)
  simpa only [selectedLabels, remainingLabels, wholeLabels, List.map_append, List.append_assoc] using h

/-- The very lists chosen from REAL endpoints partition occurrences of
all four original prefix primes and all original rough slots. -/
theorem groups_partition {r : ℕ} (N : ℕ) (p : Policy) (u : Fin 4 → ℝ)
    (v : Fin r → ℝ) (level A : ℝ) :
    let out := groups N p u v level A
    (out.1 ++ out.2.1 ++ out.2.2).Perm (wholeLabels r) := by
  unfold groups
  split_ifs with hc
  · let ac := actualTwoCapacityGreedy (weight N u v) A (remainingLabels p r)
    have hp := actualTwoCapacityGreedy_partition (weight N u v) A (remainingLabels p r)
    have hm : (ac.1 ++ selectedLabels p r ++ ac.2).Perm
        (selectedLabels p r ++ (ac.1 ++ ac.2)) := by
      simpa only [List.append_assoc] using
        (List.perm_append_comm (l₁ := ac.1) (l₂ := selectedLabels p r)).append_right ac.2
    exact hm.trans ((hp.perm.append_left (selectedLabels p r)).trans (selected_remaining_partition p r))
  · simpa only [List.append_nil] using
      (actualTwoCapacityGreedy_partition (weight N u v) A (wholeLabels r)).perm

end ImbalancedChen.P5Z.SelectedRealWholeAtomGroups

namespace ImbalancedChen.Part3.ActualWFineWordAdapter

open ActualWThreeCapacityRun ActualWResidualCompletion

def flatten {α : Type*} (g : Bins α) : List α := g.left ++ g.middle ++ g.right

private theorem putLeft_perm {α : Type*} (g : Bins α) (p : α) :
    (flatten (putLeft g p)).Perm (flatten g ++ [p]) := by
  simpa only [flatten, putLeft, List.append_assoc] using
    (List.perm_append_comm (l₁ := [p]) (l₂ := g.middle ++ g.right)).append_left g.left

private theorem putMiddle_perm {α : Type*} (g : Bins α) (p : α) :
    (flatten (putMiddle g p)).Perm (flatten g ++ [p]) := by
  simpa only [flatten, putMiddle, List.append_assoc] using
    (List.perm_append_comm (l₁ := [p]) (l₂ := g.right)).append_left (g.left ++ g.middle)

theorem trace_perm {α : Type*} {g out : Bins α} {xs : List α} (h : Trace g xs out) :
    (flatten out).Perm (flatten g ++ xs) := by
  induction h with
  | nil g => simp
  | @left g p xs out h ih =>
      exact ih.trans (by simpa only [List.append_assoc, List.singleton_append] using
        (putLeft_perm g p).append_right xs)
  | @middle g p xs out h ih =>
      exact ih.trans (by simpa only [List.append_assoc, List.singleton_append] using
        (putMiddle_perm g p).append_right xs)
  | @right g p xs out h ih =>
      simpa only [flatten, putRight, List.append_assoc, List.singleton_append] using ih

end ImbalancedChen.Part3.ActualWFineWordAdapter

namespace ImbalancedChen.P5Z.OriginalWRealEndpointCapacities

open U11Integral U1011OriginalSixteenPolicyBank U1011OriginalSixteenNearCapBoxProfiles

def middleCapacity (B : U1011OriginalSixteenPolicyBank.BoxCertificates.Box) (eta : ℚ) (N : ℕ) : ℝ :=
  (N : ℝ) ^ (2 * (nu wPolicy B eta : ℝ) - 1)

def rightCapacity (B : U1011OriginalSixteenPolicyBank.BoxCertificates.Box) (eta : ℚ) (N : ℕ) (A : ℝ) : ℝ :=
  (N : ℝ) ^ (1 - (nu wPolicy B eta : ℝ) - 2 * (delta wPolicy B eta : ℝ)) / A

end ImbalancedChen.P5Z.OriginalWRealEndpointCapacities

namespace ImbalancedChen.P5Z.OriginalWWholeRealAssignment

open U11Integral SelectedRealWholeAtomGroups OriginalWRealEndpointCapacities
open Part3.ActualWThreeCapacityRun Part3.ActualWResidualCompletion

def initial {r : ℕ} (N : ℕ) (u : LogFour) (v : Fin r → ℝ) (A : ℝ) : Bins (Fin 4 ⊕ Fin r) :=
  let ac := actualTwoCapacityGreedy (weight N u v) A [Sum.inl 1]
  ⟨ac.1, [Sum.inl 0], ac.2⟩

def suffix (r : ℕ) : List (Fin 4 ⊕ Fin r) :=
  [Sum.inl 2, Sum.inl 3] ++ (List.finRange r).map Sum.inr

def out {r : ℕ} (N : ℕ) (u : LogFour) (v : Fin r → ℝ) (B : U1011OriginalSixteenPolicyBank.BoxCertificates.Box) (eta : ℚ) (A : ℝ) :
    Bins (Fin 4 ⊕ Fin r) :=
  complete (weight N u v) A (middleCapacity B eta N) (rightCapacity B eta N A)
    (initial N u v A) (suffix r)

def groups {r : ℕ} (N : ℕ) (u : LogFour) (v : Fin r → ℝ) (B : U1011OriginalSixteenPolicyBank.BoxCertificates.Box) (eta : ℚ) (A : ℝ) :
    List (Fin 4 ⊕ Fin r) × List (Fin 4 ⊕ Fin r) × List (Fin 4 ⊕ Fin r) :=
  let g := out N u v B eta A
  (g.left, g.middle, g.right)

theorem initial_partition {r : ℕ} (N : ℕ) (u : LogFour) (v : Fin r → ℝ) (A : ℝ) :
    ((initial N u v A).left ++ (initial N u v A).middle ++ (initial N u v A).right).Perm
      [Sum.inl 0, Sum.inl 1] := by
  let ac := actualTwoCapacityGreedy (weight N u v) A [Sum.inl 1]
  have hp := actualTwoCapacityGreedy_partition (weight N u v) A [Sum.inl 1]
  have hm : (ac.1 ++ [Sum.inl 0] ++ ac.2).Perm ([Sum.inl 0] ++ (ac.1 ++ ac.2)) := by
    simpa only [List.append_assoc] using
      (List.perm_append_comm (l₁ := ac.1) (l₂ := [Sum.inl 0])).append_right ac.2
  exact hm.trans (hp.perm.append_left [Sum.inl 0])

end ImbalancedChen.P5Z.OriginalWWholeRealAssignment

namespace ImbalancedChen.P5Z.All16MarkedCommonFineSource

open PresievedRoughGateMeshReserve

/-- Exact occurrence alphabet for the REAL whole marked+rough programs.
It is separate from any independent prime-test word. -/
def occurrenceLabels {r m : ℕ} (a : Grid 4 m) (j : Grid r m) :
    Fin 4 ⊕ Fin r → Fin (m + 1) := Sum.elim a j

def wholeOccurrences (r : ℕ) : List (Fin 4 ⊕ Fin r) :=
  List.ofFn Sum.inl ++ List.ofFn Sum.inr

theorem whole_occurrences_labels {r m : ℕ} (a : Grid 4 m) (j : Grid r m) :
    (wholeOccurrences r).map (occurrenceLabels a j) = fullWord a j := by
  simp [wholeOccurrences, occurrenceLabels, fullWord, List.map_ofFn, Function.comp_def]

end ImbalancedChen.P5Z.All16MarkedCommonFineSource

namespace ImbalancedChen.P5Z.All16ComputedWholeWordAssignment

open U11Integral U1011OriginalSixteenPolicyBank
open PresievedRoughGateMeshReserve SelectedRealEndpointSupport SelectedRealWholeAtomGroups
open All16MarkedCommonFineSource
open Part3.ActualWThreeCapacityRun Part3.ActualWResidualCompletion

abbrev Key (n m r : ℕ) := CoarseGrid n × Grid 4 m × Grid r m

/-- The original residual completion consumes every unread occurrence,
independently of whether its numeric capacity licence has been proved. -/
theorem finish_trace {α : Type*} (w : α → ℝ) (A : ℝ)
    (input : List α) (initial : Bins α) :
    Trace initial input (finish w A initial input) := by
  induction input generalizing initial with
  | nil => exact Trace.nil initial
  | cons p xs ih =>
      unfold finish
      split_ifs with hfit
      · exact Trace.left initial p (ih (putLeft initial p))
      · exact Trace.right initial p (ih (putRight initial p))

/-- Every branch of the actual original W program has an occurrence
trace.  The overflowing slot enters the middle exactly once, and the
original unread suffix is consumed by `finish`. -/
theorem complete_trace {α : Type*} (w : α → ℝ) (A B C : ℝ)
    (input : List α) (initial : Bins α) :
    Trace initial input (complete w A B C initial input) := by
  induction input generalizing initial with
  | nil => exact Trace.nil initial
  | cons p xs ih =>
      unfold complete
      rw [run]
      split_ifs with hleft hmiddle hright
      · exact Trace.left initial p (ih (putLeft initial p))
      · exact Trace.middle initial p (ih (putMiddle initial p))
      · exact Trace.right initial p (ih (putRight initial p))
      · exact Trace.middle initial p (finish_trace w A xs (putMiddle initial p))

/-- The actual G W assignment partitions all four marked positions and
every residual position.  There is no `hpart` or successful-run input. -/
theorem W_groups_partition {r : ℕ} (N : ℕ) (u : Fin 4 → ℝ)
    (v : Fin r → ℝ) (B : U1011OriginalSixteenPolicyBank.BoxCertificates.Box) (eta : ℚ) (A : ℝ) :
    let g := OriginalWWholeRealAssignment.groups N u v B eta A
    (g.1 ++ g.2.1 ++ g.2.2).Perm (wholeLabels r) := by
  have ht := complete_trace (weight N u v) A
    (OriginalWRealEndpointCapacities.middleCapacity B eta N)
    (OriginalWRealEndpointCapacities.rightCapacity B eta N A)
    (OriginalWWholeRealAssignment.suffix r)
    (OriginalWWholeRealAssignment.initial N u v A)
  have hp := Part3.ActualWFineWordAdapter.trace_perm ht
  have hs := (OriginalWWholeRealAssignment.initial_partition N u v A).append_right
    (OriginalWWholeRealAssignment.suffix r)
  have hword : [Sum.inl (0 : Fin 4), Sum.inl 1] ++
      OriginalWWholeRealAssignment.suffix r = wholeLabels r := by
    simp [OriginalWWholeRealAssignment.suffix, wholeLabels, front]
  simpa only [OriginalWWholeRealAssignment.groups, OriginalWWholeRealAssignment.out,
    Part3.ActualWFineWordAdapter.flatten, hword] using hp.trans hs

def ownerBox {n m r : ℕ} (k : Key n m r) : U1011OriginalSixteenPolicyBank.BoxCertificates.Box :=
  U1011OriginalFifteenNativeGridCells.gridBox n k.1

def ownerPolicy {n m r : ℕ} (k : Key n m r) : Policy :=
  U1011OriginalSixteenStaticNativeCompiler.boxPolicy (ownerBox k)

/-- The literal original run level nu-2*delta, distinct from both the
physical residual exponent and the coefficient's common beta level. -/
def runLevel {n m r : ℕ} (eta : ℚ) (k : Key n m r) : ℝ :=
  (U1011OriginalSixteenNearCapBoxProfiles.nu (ownerPolicy k) (ownerBox k) eta : ℝ) -
    2 * (U1011OriginalSixteenNearCapBoxProfiles.delta (ownerPolicy k) (ownerBox k) eta : ℝ)

/-- Computed ONCE from a whole atom's real upper endpoints.  The W
branch uses the original first-two-slot initialization and overflow
completion; the other fifteen policies use their original selected
mask and full-word low-capacity repair. -/
def occurrenceGroups (n N m r : ℕ) (eta : ℚ) (A : ℝ) (k : Key n m r) :
    List (Fin 4 ⊕ Fin r) × List (Fin 4 ⊕ Fin r) × List (Fin 4 ⊕ Fin r) :=
  if ownerPolicy k = wPolicy then
    OriginalWWholeRealAssignment.groups N
      (logPrimeMeshHi 0 1 m k.2.1) (logPrimeMeshHi 0 1 m k.2.2) (ownerBox k) eta A
  else
    SelectedRealWholeAtomGroups.groups N (ownerPolicy k)
      (logPrimeMeshHi 0 1 m k.2.1) (logPrimeMeshHi 0 1 m k.2.2) (runLevel eta k) A

def labelGroups (n N m r : ℕ) (eta : ℚ) (A : ℝ) (k : Key n m r) :
    List (Fin (m + 1)) × List (Fin (m + 1)) × List (Fin (m + 1)) :=
  let g := occurrenceGroups n N m r eta A k
  let labels := occurrenceLabels k.2.1 k.2.2
  (g.1.map labels, g.2.1.map labels, g.2.2.map labels)

theorem occurrenceGroups_of_W {n N m r : ℕ} (eta : ℚ) (A : ℝ) (k : Key n m r)
    (hW : U1011OriginalSixteenStaticNativeCompiler.boxPolicy
      (U1011OriginalFifteenNativeGridCells.gridBox n k.1) = wPolicy) :
    occurrenceGroups n N m r eta A k = OriginalWWholeRealAssignment.groups N
      (logPrimeMeshHi 0 1 m k.2.1) (logPrimeMeshHi 0 1 m k.2.2)
      (U1011OriginalFifteenNativeGridCells.gridBox n k.1) eta A := by
  simp only [occurrenceGroups, ownerPolicy, ownerBox, hW, if_true]

theorem labelGroups_of_W {n N m r : ℕ} (eta : ℚ) (A : ℝ) (k : Key n m r)
    (hW : U1011OriginalSixteenStaticNativeCompiler.boxPolicy
      (U1011OriginalFifteenNativeGridCells.gridBox n k.1) = wPolicy) :
    labelGroups n N m r eta A k =
      let g := OriginalWWholeRealAssignment.groups N
        (logPrimeMeshHi 0 1 m k.2.1) (logPrimeMeshHi 0 1 m k.2.2)
        (U1011OriginalFifteenNativeGridCells.gridBox n k.1) eta A
      (g.1.map (occurrenceLabels k.2.1 k.2.2),
        g.2.1.map (occurrenceLabels k.2.1 k.2.2),
        g.2.2.map (occurrenceLabels k.2.1 k.2.2)) := by
  simp only [labelGroups, occurrenceGroups_of_W eta A k hW]

theorem occurrenceGroups_partition (n N m r : ℕ) (eta : ℚ) (A : ℝ) (k : Key n m r) :
    let g := occurrenceGroups n N m r eta A k
    (g.1 ++ g.2.1 ++ g.2.2).Perm (wholeLabels r) := by
  unfold occurrenceGroups
  split_ifs with hW
  · exact W_groups_partition N _ _ _ eta A
  · exact SelectedRealWholeAtomGroups.groups_partition N _ _ _ _ A

/-- The finite original occurrence convention [p4,p3,p2,p1] agrees
with G's independently defined common marked word, also at rank zero. -/
theorem wholeLabels_eq_wholeOccurrences (r : ℕ) : wholeLabels r = wholeOccurrences r := by
  have hf : front = List.ofFn (fun i : Fin 4 => i) := by rfl
  simp only [wholeLabels, wholeOccurrences, hf, List.finRange, List.map_ofFn,
    Function.comp_def]

/-- The precise lists used in every gamma below form the full marked
and residual common word.  No partition premise remains at the source
or restoring-scalar consumer. -/
theorem labelGroups_partition (n N m r : ℕ) (eta : ℚ) (A : ℝ) (k : Key n m r) :
    let g := labelGroups n N m r eta A k
    (g.1 ++ g.2.1 ++ g.2.2).Perm (fullWord k.2.1 k.2.2) := by
  have hp := (occurrenceGroups_partition n N m r eta A k).map
    (occurrenceLabels k.2.1 k.2.2)
  simpa only [labelGroups, List.map_append, wholeLabels_eq_wholeOccurrences,
    whole_occurrences_labels] using hp


open ImbalancedChen.Part3 OriginalJointPresievedCompiler OriginalCommonBetaActualParameters
open ActualInnerPerLabelGamma (multiplicity gamma)
open SameWholeAssignmentPerLabel (support attachedSupport attachedGamma)

/-- The certified cell uses the three groups actually computed by the
original selected-mask or W algorithm on the real upper endpoints. -/
theorem whole_cell_computed_signed_PP_tensor {n N m r k P : ℕ} (hN : 1 < N)
    {η : ℚ} (hη : 0 < η) {ν ε : ℝ} (hν : 0 < ν) (hε : 0 < ε)
    (hbudget : ε < epsilonBudget n η ν)
    {M : Set (ℝ × ℝ)} {c : CoarseGrid n} {a : Grid 4 m} {j : Grid r m}
    (h : WholeCell η (ν * ε ^ 2) M c a j)
    (hω : ν * ε ^ 2 ≤ cellZeta n η c) (A : ℝ)
    (W : (Fin k → Fin (P + 1)) → ℝ) :
    let w := (N : ℝ) ^ (ν * ε ^ 2)
    let L := (N : ℝ) ^ (ν * ε)
    let cap := cellCap n N η c
    let B := commonAlphabet N m
    let Q := wholeCellModuli N η (ν * ε ^ 2) c a j
    let ρ := jointPresievedSigma n N η w L (nativeMask M N)
    let g := labelGroups n N m r η A (c, a, j)
    let H (q : ℕ) := ∑ t ∈ labelledPrimeTuples k P, W t *
      ((if Nat.ModEq q (labelledProduct t) N then (1 : ℝ) else 0) -
        (if Nat.Coprime (labelledProduct t) q then (1 : ℝ) else 0) / (Nat.totient q : ℝ))
    Q ⊆ jointSupport n N η w (nativeMask M N) ∧
      primeProductSignedError k P N Q ρ W =
        ∑ x ∈ support B g.1, ∑ y ∈ support B g.2.1,
          ∑ d ∈ attachedSupport B g.2.2 N cap w,
            (((-1 : ℝ) ^ r / (All16FineMeshGateScalar.meshMultiplicity j : ℝ)) *
              (multiplicity g.1 : ℝ) * (multiplicity g.2.1 : ℝ) * (multiplicity g.2.2 : ℝ)) *
            gamma B g.1 x * gamma B g.2.1 y * attachedGamma B g.2.2 N cap r w L d *
              H (x * y * d) := by
  let key : Key n m r := (c, a, j)
  let g := labelGroups n N m r η A key
  exact whole_cell_signed_PP_tensor hN hη hν hε hbudget h hω g.1 g.2.1 g.2.2
    (labelGroups_partition n N m r η A key).symm W

end ImbalancedChen.P5Z.All16ComputedWholeWordAssignment

end
