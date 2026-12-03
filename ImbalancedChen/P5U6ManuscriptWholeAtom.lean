import ImbalancedChen.P5U6ManuscriptAdmission
import ImbalancedChen.P5U6ManuscriptHarmonic
import ImbalancedChen.P5OriginalStartsRoundingWalls
import ImbalancedChen.ActualPrimeFineWordMultiplicity

/-! The raw sixth-row coefficient on a fixed fine atom away from the
original marked-row, cap-lookup and cube walls. The two marked primes
belong to the full word whose labels determine the wall test. -/

namespace ImbalancedChen.P5U6CausalLevelGeometry

noncomputable section
open scoped Classical List BigOperators
open Filter
open P2PhysicalIncomingPrefixCells (CapPlan)
open P2LowerCapPlanIntegerRetention (coordinate run)
open P2OriginalPairRootRoughProducer (pairPolicy pairRoot pair_policy_support_iff)
open P2ActualPairPlanRawSupport (PlanCeiling)
open P2LowerCanonicalRetainedTrace (actual_chosen_eq_canonical)
open P5CausalPrimeCorrectionPayment (cutoff)
open P5OriginalStartsCommonBetaCount
  (compactPolicyWallCount compactPolicyWallForms compactPolicyWallHeights compactPolicyWallForms_ne_zero
    compact_pair_continuation_stable)

private theorem fine_label_log_interval {N j p : ℕ} (hN : 1 < N) {tau : ℝ}
    (hp : p ∈ actualPrimeFineLabelFinset N tau j) :
    tau * j ≤ coordinate N p ∧ coordinate N p < tau * ((j : ℝ) + 1) := by
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  have hmem := mem_actualPrimeFineLabelFinset.mp hp
  have hpow := P2LowerCapPlanIntegerRetention.coordinate_power hNr hmem.1.pos
  refine ⟨(Real.rpow_le_rpow_left_iff hNr).mp ?_, (Real.rpow_lt_rpow_left_iff hNr).mp ?_⟩
  · rw [hpow]; exact hmem.2.2.1
  · rw [hpow]; exact hmem.2.2.2

private theorem fine_atom_log_close {r N : ℕ} (hN : 1 < N) {tau : ℝ}
    (label : Fin r → ℕ) (x y : Fin r → ℕ)
    (hx : ∀ i, x i ∈ actualPrimeFineLabelFinset N tau (label i))
    (hy : ∀ i, y i ∈ actualPrimeFineLabelFinset N tau (label i)) :
    ∀ i, |actualPrimeTupleLog N x i - actualPrimeTupleLog N y i| ≤ tau := by
  intro i
  have hb := fine_label_log_interval hN (hx i)
  have hc := fine_label_log_interval hN (hy i)
  change |coordinate N (x i) - coordinate N (y i)| ≤ tau
  exact abs_le.mpr ⟨by linarith only [hb.1, hc.2], by linarith only [hb.2, hc.1]⟩

private def manuscriptMarkedPair {r : ℕ} (hr : 2 ≤ r) (x : Fin r → ℕ) : ℕ × ℕ :=
  (x ⟨1, by omega⟩, x ⟨0, by omega⟩)

private def manuscriptMarkedLog {r : ℕ} (hr : 2 ≤ r) : (Fin r → ℝ) →L[ℝ] Point :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj
    (if i = (0 : Fin 2) then ⟨1, by omega⟩ else ⟨0, by omega⟩)

/-- The original pair-carrier walls followed by the frozen trace walls.
The pair coordinates in the manuscript are read from slots two and one. -/
def manuscriptAtomWallForms {r : ℕ} (hr : 2 ≤ r) (mesh : ℕ) :
    Fin (5 + compactPolicyWallCount r mesh) → (Fin r → ℝ) →L[ℝ] ℝ :=
  Fin.append (fun j => (manuscriptRowForms j).comp (manuscriptMarkedLog hr))
    (compactPolicyWallForms r mesh)

def manuscriptAtomWallHeights {r mesh : ℕ} (P : CapPlan 5 mesh) (left right seed : ℝ) :
    Fin (5 + compactPolicyWallCount r mesh) → ℝ :=
  Fin.append manuscriptRowCaps (compactPolicyWallHeights P left right seed)

theorem manuscriptAtomWallForms_ne_zero {r : ℕ} (hr : 2 ≤ r) (mesh : ℕ)
    (i : Fin (5 + compactPolicyWallCount r mesh)) : manuscriptAtomWallForms hr mesh i ≠ 0 := by
  refine Fin.addCases ?_ ?_ i
  · intro j hj
    simp only [manuscriptAtomWallForms, Fin.append_left] at hj
    apply manuscriptRowForms_ne_zero j
    ext z
    let x : Fin r → ℝ := fun k => if k.val = 0 then z 1 else z 0
    have hx : manuscriptMarkedLog hr x = z := by
      funext k
      fin_cases k <;> simp [manuscriptMarkedLog, x]
    have heq := congrArg (fun f : (Fin r → ℝ) →L[ℝ] ℝ => f x) hj
    simpa only [ContinuousLinearMap.comp_apply, hx, zero_apply] using heq
  · intro j
    simpa only [manuscriptAtomWallForms, Fin.append_right] using compactPolicyWallForms_ne_zero j

private theorem manuscriptAtom_row_wall_gap {r mesh : ℕ} (hr : 2 ≤ r) (P : CapPlan 5 mesh)
    (left right seed : ℝ) {x : Fin r → ℝ} {delta : ℝ}
    (haway : x ∉ primeAffineWallStrip (manuscriptAtomWallForms hr mesh)
      (manuscriptAtomWallHeights P left right seed) delta) (j : Fin 5) :
    delta < |manuscriptRowForms j (manuscriptMarkedLog hr x) - manuscriptRowCaps j| :=
  lt_of_not_ge fun hj => haway ⟨Fin.castAdd (compactPolicyWallCount r mesh) j, by
    simpa only [manuscriptAtomWallForms, manuscriptAtomWallHeights, Fin.append_left,
      ContinuousLinearMap.comp_apply] using hj⟩

private theorem manuscriptMarkedRow_eq_on_atom {r N : ℕ} (hr : 2 ≤ r) (hN : 1 < N)
    {tau delta : ℝ} (ht : 0 < tau) (hwidth : 4 * tau ≤ delta) (label : Fin r → ℕ) (x y : Fin r → ℕ)
    (hx : ∀ i, x i ∈ actualPrimeFineLabelFinset N tau (label i))
    (hy : ∀ i, y i ∈ actualPrimeFineLabelFinset N tau (label i))
    (haway : ∀ j, delta < |manuscriptRowForms j (manuscriptMarkedLog hr (actualPrimeTupleLog N x)) -
        manuscriptRowCaps j|) :
    manuscriptMarkedPair hr x ∈ manuscriptRows N (fun _ => False) ↔
      manuscriptMarkedPair hr y ∈ manuscriptRows N (fun _ => False) := by
  have hmem (z : Fin r → ℕ) (hz : ∀ i, z i ∈ actualPrimeFineLabelFinset N tau (label i)) :
      manuscriptMarkedPair hr z ∈ manuscriptRows N (fun _ => False) ↔
        manuscriptMarkedLog hr (actualPrimeTupleLog N z) ∈ manuscriptAdoptedDomain := by
    let p : Fin 2 → ℕ := ![(manuscriptMarkedPair hr z).1, (manuscriptMarkedPair hr z).2]
    have hp (i : Fin 2) : (p i).Prime ∧ ¬p i ∣ N := by
      fin_cases i
      · exact ⟨(mem_actualPrimeFineLabelFinset.mp (hz ⟨1, by omega⟩)).1,
          (mem_actualPrimeFineLabelFinset.mp (hz ⟨1, by omega⟩)).2.1⟩
      · exact ⟨(mem_actualPrimeFineLabelFinset.mp (hz ⟨0, by omega⟩)).1,
          (mem_actualPrimeFineLabelFinset.mp (hz ⟨0, by omega⟩)).2.1⟩
    have hlog : actualPrimeTupleLog N p = manuscriptMarkedLog hr (actualPrimeTupleLog N z) := by
      funext i
      fin_cases i <;> rfl
    exact (manuscriptPrimePairs_iff_rows hN p).symm.trans
      ((mem_manuscriptPrimePairs_iff hN).trans (by rw [hlog, and_iff_right hp]))
  let u := manuscriptMarkedLog hr (actualPrimeTupleLog N x)
  let v := manuscriptMarkedLog hr (actualPrimeTupleLog N y)
  have hclose := fine_atom_log_close hN label x y hx hy
  have h₀ : |u 0 - v 0| ≤ tau := hclose ⟨1, by omega⟩
  have h₁ : |u 1 - v 1| ≤ tau := hclose ⟨0, by omega⟩
  have hu := abs_le.mp h₀
  have hv := abs_le.mp h₁
  have hdist (j : Fin 5) : |manuscriptRowForms j u - manuscriptRowForms j v| ≤ 4 * tau := by
    fin_cases j
    · change |(-u 0) - (-v 0)| ≤ _
      exact abs_le.mpr ⟨by linarith only [hu.2, ht], by linarith only [hu.1, ht]⟩
    · change |u 0 - v 0| ≤ _
      exact h₀.trans (by linarith only [ht])
    · change |(-u 1) - (-v 1)| ≤ _
      exact abs_le.mpr ⟨by linarith only [hv.2, ht], by linarith only [hv.1, ht]⟩
    · change |u 1 - v 1| ≤ _
      exact h₁.trans (by linarith only [ht])
    · change |(u 0 + (5 / 2 : ℝ) * u 1) - (v 0 + (5 / 2 : ℝ) * v 1)| ≤ _
      exact abs_le.mpr ⟨by linarith only [hu.1, hv.1, ht], by linarith only [hu.2, hv.2, ht]⟩
  have hside (j : Fin 5) :
      (manuscriptRowForms j u < manuscriptRowCaps j ∧ manuscriptRowForms j v < manuscriptRowCaps j) ∨
      (manuscriptRowCaps j < manuscriptRowForms j u ∧ manuscriptRowCaps j < manuscriptRowForms j v) := by
    have hdiff := abs_le.mp ((hdist j).trans hwidth)
    have hgap : delta < |manuscriptRowForms j u - manuscriptRowCaps j| := haway j
    by_cases hj : manuscriptRowForms j u < manuscriptRowCaps j
    · rw [abs_of_neg (sub_neg.mpr hj)] at hgap
      exact Or.inl ⟨hj, by linarith only [hgap, hdiff.1]⟩
    · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt hj))] at hgap
      exact Or.inr ⟨by linarith only [hgap, ht, hwidth], by linarith only [hgap, hdiff.2]⟩
  rw [hmem x hx, hmem y hy]
  change u ∈ manuscriptAdoptedDomain ↔ v ∈ manuscriptAdoptedDomain
  constructor
  · intro hd
    apply manuscriptAdoptedDomain_of_lt_rowCaps
    intro j
    exact (hside j).elim And.right fun h =>
      (not_lt_of_ge (manuscriptAdoptedDomain_le_rowCaps hd j) h.1).elim
  · intro hd
    apply manuscriptAdoptedDomain_of_lt_rowCaps
    intro j
    exact (hside j).elim And.left fun h =>
      (not_lt_of_ge (manuscriptAdoptedDomain_le_rowCaps hd j) h.2).elim

/-- The exact retained-support test and its Möbius sign agree throughout
an ordered marked atom away from the finite trace walls. The small cutoff
and the rough carrier are the common ones used by the physical count. -/
theorem manuscript_pairPolicy_rough_coefficient_eq_on_atom {r mesh N : ℕ}
    (P : CapPlan 5 mesh) (left right seed : ℝ) (hends : left < right) (hN : 1 < N)
    {precision tau delta : ℝ} (htau : 0 < tau) (hwidth : ((r : ℝ) + 3) * tau ≤ delta)
    (label : Fin r → ℕ) (x y : Fin r → ℕ)
    (hx : ∀ i, x i ∈ actualPrimeFineLabelFinset N tau (label i))
    (hy : ∀ i, y i ∈ actualPrimeFineLabelFinset N tau (label i))
    (haway : actualPrimeTupleLog N x ∉ primeAffineWallStrip (compactPolicyWallForms r mesh)
      (compactPolicyWallHeights P left right seed) delta)
    (p q : ℕ × ℕ) (xs ys : List ℕ)
    (hxword : List.ofFn x = p.2 :: p.1 :: xs) (hyword : List.ofFn y = q.2 :: q.1 :: ys)
    (hxsub : xs <+ roughPrimeUniverse N (Nat.ceil (cutoff N))
      (manuscriptBetaCutoff N precision) (cutoff N))
    (hysub : ys <+ roughPrimeUniverse N (Nat.ceil (cutoff N))
      (manuscriptBetaCutoff N precision) (cutoff N)) :
    fixedEvenRoughCoefficient (pairPolicy P left right seed N p) N (Nat.ceil (cutoff N))
        (manuscriptBetaCutoff N precision) (cutoff N) xs.prod =
      fixedEvenRoughCoefficient (pairPolicy P left right seed N q) N (Nat.ceil (cutoff N))
        (manuscriptBetaCutoff N precision) (cutoff N) ys.prod := by
  let cap := Nat.ceil (cutoff N)
  let w := manuscriptBetaCutoff N precision
  have hclose := fine_atom_log_close hN label x y hx hy
  have hxlen := congrArg List.length hxword
  have hylen := congrArg List.length hyword
  simp only [List.length_ofFn, List.length_cons] at hxlen hylen
  have hr : 2 ≤ r := by omega
  have hlen : xs.length = ys.length := by omega
  have hlogword (z : Fin r → ℕ) (t : ℕ × ℕ) (ps : List ℕ)
      (hz : List.ofFn z = t.2 :: t.1 :: ps) :
      List.ofFn (actualPrimeTupleLog N z) = coordinate N t.2 :: coordinate N t.1 :: ps.map (coordinate N) := by
    change List.ofFn (coordinate N ∘ z) = _
    rw [← List.map_ofFn, hz, List.map_cons, List.map_cons]
  have htrace := compact_pair_continuation_stable P left right seed tau delta hends htau
    (actualPrimeTupleLog N x) (actualPrimeTupleLog N y) hr hclose hwidth haway
  simp only [hlogword x p xs hxword, hlogword y q ys hyword, List.take_succ_cons,
    List.take_zero, List.drop_succ_cons, List.drop_zero] at htrace
  change (run P left right (pairRoot N p seed) (xs.map (coordinate N))).accepted =
    (run P left right (pairRoot N q seed) (ys.map (coordinate N))).accepted at htrace
  have hret (t : ℕ × ℕ) (ps : List ℕ) (hs : ps <+ roughPrimeUniverse N cap w (cutoff N)) :
      ps.prod ∈ fixedEvenRoughSupport (pairPolicy P left right seed N t) N cap w (cutoff N) ↔
        (run P left right (pairRoot N t seed) (ps.map (coordinate N))).accepted = true := by
    rw [pair_policy_support_iff]
    constructor
    · rintro ⟨chosen, hsub, hpass, hprod⟩
      have heq := (actual_chosen_eq_canonical N cap w (cutoff N) chosen hsub hprod).trans
        (actual_chosen_eq_canonical N cap w (cutoff N) ps hs rfl).symm
      simpa only [heq] using hpass
    · intro hp
      exact ⟨ps, hs, hp, rfl⟩
  have hsame := (hret p xs hxsub).trans
    ((Iff.of_eq (congrArg (fun pass : Bool => pass = true) htrace)).trans (hret q ys hysub).symm)
  unfold fixedEvenRoughCoefficient firstExitRetainedCoefficient
  change ((if xs.prod ∈ fixedEvenRoughSupport (pairPolicy P left right seed N p) N cap w (cutoff N)
      then ArithmeticFunction.moebius xs.prod else 0 : ℤ) : ℝ) =
    ((if ys.prod ∈ fixedEvenRoughSupport (pairPolicy P left right seed N q) N cap w (cutoff N)
      then ArithmeticFunction.moebius ys.prod else 0 : ℤ) : ℝ)
  by_cases hp : xs.prod ∈ fixedEvenRoughSupport (pairPolicy P left right seed N p) N cap w (cutoff N)
  · have hq := hsame.mp hp
    have hsfX := fixedEvenRoughSupport_squarefree _ _ _ _ _ hp
    have hsfY := fixedEvenRoughSupport_squarefree _ _ _ _ _ hq
    have hrank (ps : List ℕ) (hs : ps <+ roughPrimeUniverse N cap w (cutoff N)) :
        ArithmeticFunction.cardFactors ps.prod = ps.length := by
      change ps.prod.primeFactorsList.length = ps.length
      exact ((congrArg List.length (actual_chosen_eq_canonical N cap w (cutoff N) ps hs rfl)).trans
        List.length_reverse).symm
    rw [if_pos hp, if_pos hq, ArithmeticFunction.moebius_apply_of_squarefree hsfX,
      ArithmeticFunction.moebius_apply_of_squarefree hsfY, hrank xs hxsub, hrank ys hysub, hlen]
  · rw [if_neg hp, if_neg (fun hq => hp (hsame.mpr hq))]

private theorem ofFn_eq_marked_word {r : ℕ} (hr : 2 ≤ r) (x : Fin r → ℕ) :
    List.ofFn x = (manuscriptMarkedPair hr x).2 :: (manuscriptMarkedPair hr x).1 ::
      (List.ofFn x).drop 2 := by
  have htake : (List.ofFn x).take 2 = [(manuscriptMarkedPair hr x).2, (manuscriptMarkedPair hr x).1] := by
    apply List.ext_getElem
    · simp [Nat.min_eq_left hr]
    · intro i hi hi'
      have hi2 : i < 2 := by simpa using hi'
      interval_cases i <;> simp [manuscriptMarkedPair]
  calc
    _ = (List.ofFn x).take 2 ++ (List.ofFn x).drop 2 := (List.take_append_drop ..).symm
    _ = _ := by rw [htake]; rfl

/-- The rough coefficient with the original unpaired row selector imposed.
Only the rough slots contribute to its Möbius sign. -/
def manuscriptMarkedRoughCoefficient {r mesh : ℕ} (hr : 2 ≤ r) (P : CapPlan 5 mesh)
    (left right seed : ℝ) (N : ℕ) (precision : ℝ) (x : Fin r → ℕ) : ℝ :=
  let t := manuscriptMarkedPair hr x
  if t ∈ manuscriptRows N (fun _ => False) then
    fixedEvenRoughCoefficient (pairPolicy P left right seed N t) N (Nat.ceil (cutoff N))
      (manuscriptBetaCutoff N precision) (cutoff N) ((List.ofFn x).drop 2).prod
  else 0

/-- The whole-atom coefficient includes the marked selector as well as
the first-exit policy. It is constant away from the combined walls. -/
theorem manuscriptMarkedRoughCoefficient_eq_on_atom {r mesh N : ℕ} (hr : 2 ≤ r)
    (P : CapPlan 5 mesh) (left right seed : ℝ) (hends : left < right) (hN : 1 < N)
    {precision tau delta : ℝ} (htau : 0 < tau) (hwidth : ((r : ℝ) + 3) * tau ≤ delta)
    (label : Fin r → ℕ) (x y : Fin r → ℕ)
    (hx : ∀ i, x i ∈ actualPrimeFineLabelFinset N tau (label i))
    (hy : ∀ i, y i ∈ actualPrimeFineLabelFinset N tau (label i))
    (haway : actualPrimeTupleLog N x ∉ primeAffineWallStrip (manuscriptAtomWallForms hr mesh)
      (manuscriptAtomWallHeights P left right seed) delta)
    (hxsub : (List.ofFn x).drop 2 <+ roughPrimeUniverse N (Nat.ceil (cutoff N))
      (manuscriptBetaCutoff N precision) (cutoff N))
    (hysub : (List.ofFn y).drop 2 <+ roughPrimeUniverse N (Nat.ceil (cutoff N))
      (manuscriptBetaCutoff N precision) (cutoff N)) :
    manuscriptMarkedRoughCoefficient hr P left right seed N precision x =
      manuscriptMarkedRoughCoefficient hr P left right seed N precision y := by
  have htrace : actualPrimeTupleLog N x ∉ primeAffineWallStrip (compactPolicyWallForms r mesh)
      (compactPolicyWallHeights P left right seed) delta := by
    rintro ⟨j, hj⟩
    exact haway ⟨Fin.natAdd 5 j, by
      simpa only [manuscriptAtomWallForms, manuscriptAtomWallHeights, Fin.append_right] using hj⟩
  have hrreal : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hwidth' : 4 * tau ≤ delta :=
    (mul_le_mul_of_nonneg_right (by linarith only [hrreal] : (4 : ℝ) ≤ r + 3) htau.le).trans hwidth
  have hmarked := manuscriptMarkedRow_eq_on_atom hr hN htau hwidth' label x y hx hy
    (manuscriptAtom_row_wall_gap hr P left right seed haway)
  unfold manuscriptMarkedRoughCoefficient
  by_cases hrow : manuscriptMarkedPair hr x ∈ manuscriptRows N (fun _ => False)
  · rw [if_pos hrow, if_pos (hmarked.mp hrow)]
    exact manuscript_pairPolicy_rough_coefficient_eq_on_atom P left right seed hends hN htau hwidth
      label x y hx hy htrace _ _ _ _ (ofFn_eq_marked_word hr x) (ofFn_eq_marked_word hr y) hxsub hysub
  · rw [if_neg hrow, if_neg (fun hyrow => hrow (hmarked.mpr hyrow))]

/-- The two marked slots each have multiplicity one in a stable atom.
Their labels are distinct from each other and from every rough label. -/
theorem manuscriptMarkedAtom_distinct_labels {r mesh N : ℕ} (hr : 2 ≤ r) (hN : 1 < N)
    (P : CapPlan 5 mesh) (left right seed : ℝ) {precision tau delta : ℝ}
    (hwidth : tau ≤ delta) (label : Fin r → ℕ) (x : Fin r → ℕ)
    (hbox : ∀ i, x i ∈ actualPrimeFineLabelFinset N tau (label i))
    (hrow : (x ⟨1, by omega⟩, x ⟨0, by omega⟩) ∈ manuscriptRows N (fun _ => False))
    (hsub : (List.ofFn x).drop 2 <+ roughPrimeUniverse N (Nat.ceil (cutoff N))
      (manuscriptBetaCutoff N precision) (cutoff N))
    (haway : actualPrimeTupleLog N x ∉ primeAffineWallStrip (manuscriptAtomWallForms hr mesh)
      (manuscriptAtomWallHeights P left right seed) delta) :
    label ⟨0, by omega⟩ ≠ label ⟨1, by omega⟩ ∧
      ∀ i : Fin r, 2 ≤ i.val → label i ≠ label ⟨0, by omega⟩ ∧ label i ≠ label ⟨1, by omega⟩ := by
  let i₀ : Fin r := ⟨0, by omega⟩
  let i₁ : Fin r := ⟨1, by omega⟩
  let u := coordinate N (x i₁)
  let v := coordinate N (x i₀)
  have hdom := mem_currentChenUpsilon6LogRectangle.mp (manuscriptRows_mem_domain hN hrow).1
  have huA : a ≤ u := hdom.1
  have huH : u < h := hdom.2.1
  have hvH : h ≤ v := hdom.2.2.1
  have huGap : delta < |a - u| := by
    have hh := manuscriptAtom_row_wall_gap hr P left right seed haway 0
    change delta < |-u - -a| at hh
    rwa [show -u - -a = a - u by ring] at hh
  have hvGap : delta < |h - v| := by
    have hh := manuscriptAtom_row_wall_gap hr P left right seed haway 2
    change delta < |-v - -h| at hh
    rwa [show -v - -h = h - v by ring] at hh
  rw [abs_of_nonpos (sub_nonpos.mpr huA)] at huGap
  rw [abs_of_nonpos (sub_nonpos.mpr hvH)] at hvGap
  have hlabelClose (i j : Fin r) (hij : label i = label j) :
      coordinate N (x i) - coordinate N (x j) ≤ tau := by
    have hi := (fine_label_log_interval hN (hbox i)).2
    have hj := (fine_label_log_interval hN (hbox j)).1
    rw [hij] at hi
    linarith only [hi, hj]
  refine ⟨?_, ?_⟩
  · intro heq
    have hc : v - u ≤ tau := hlabelClose i₀ i₁ heq
    linarith only [hvGap, huH, hwidth, hc]
  · intro i hi
    have htail : x i ∈ (List.ofFn x).drop 2 := by
      rw [List.mem_iff_getElem]
      refine ⟨i.val - 2, by simp only [List.length_drop, List.length_ofFn]; omega, ?_⟩
      simp only [List.getElem_drop, List.getElem_ofFn]
      congr
      omega
    have hupper := mem_roughPrimeUniverse_upper (hsub.subset htail)
    have hNr : (1 : ℝ) < N := by exact_mod_cast hN
    have hiA : coordinate N (x i) < a := by
      apply (Real.rpow_lt_rpow_left_iff hNr).mp
      rw [P2LowerCapPlanIntegerRetention.coordinate_power hNr
        (mem_actualPrimeFineLabelFinset.mp (hbox i)).1.pos]
      exact hupper
    constructor
    · intro heq
      have hc : v - coordinate N (x i) ≤ tau := hlabelClose i₀ i heq.symm
      linarith only [hvGap, huA, huH, hiA, hwidth, hc]
    · intro heq
      have hc : u - coordinate N (x i) ≤ tau := hlabelClose i₁ i heq.symm
      linarith only [huGap, hiA, hwidth, hc]

private theorem multiplicity_cons_of_absent (k : ℕ) (tail : List ℕ) (hk : k ∉ tail) :
    actualPrimeFineWordMultiplicity (k :: tail) = actualPrimeFineWordMultiplicity tail := by
  unfold actualPrimeFineWordMultiplicity
  rw [List.toFinset_cons, Finset.prod_insert (show k ∉ tail.toFinset from fun hp => hk (List.mem_toFinset.mp hp)),
    List.count_cons_self, List.count_eq_zero_of_not_mem hk]
  simp only [zero_add, Nat.factorial_one, one_mul]
  apply Finset.prod_congr rfl
  intro j hj
  have hkj : k ≠ j := by
    intro heq
    apply hk
    rw [heq]
    exact List.mem_toFinset.mp hj
  rw [List.count_cons_of_ne hkj]

/-- The whole ordered label word has exactly the factorial from the
rough slots. The original two marked factors introduce no extra divisor
when applying the whole-box multiplicity formula. -/
theorem manuscriptMarkedAtom_rough_multiplicity {r mesh N : ℕ} (hr : 2 ≤ r) (hN : 1 < N)
    (P : CapPlan 5 mesh) (left right seed : ℝ) {precision tau delta : ℝ}
    (hwidth : tau ≤ delta) (label : Fin r → ℕ) (x : Fin r → ℕ)
    (hbox : ∀ i, x i ∈ actualPrimeFineLabelFinset N tau (label i))
    (hrow : (x ⟨1, by omega⟩, x ⟨0, by omega⟩) ∈ manuscriptRows N (fun _ => False))
    (hsub : (List.ofFn x).drop 2 <+ roughPrimeUniverse N (Nat.ceil (cutoff N))
      (manuscriptBetaCutoff N precision) (cutoff N))
    (haway : actualPrimeTupleLog N x ∉ primeAffineWallStrip (manuscriptAtomWallForms hr mesh)
      (manuscriptAtomWallHeights P left right seed) delta) :
    actualPrimeFineWordMultiplicity (List.ofFn label) =
      actualPrimeFineWordMultiplicity ((List.ofFn label).drop 2) := by
  let i₀ : Fin r := ⟨0, by omega⟩
  let i₁ : Fin r := ⟨1, by omega⟩
  let tail := (List.ofFn label).drop 2
  obtain ⟨hpair, htail⟩ := manuscriptMarkedAtom_distinct_labels hr hN P left right seed
    hwidth label x hbox hrow hsub haway
  have habsent (k : ℕ) (hk : ∀ i : Fin r, 2 ≤ i.val → label i ≠ k) : k ∉ tail := by
    intro hmem
    obtain ⟨j, hj, hjv⟩ := List.mem_iff_getElem.mp hmem
    change j < ((List.ofFn label).drop 2).length at hj
    simp only [List.length_drop, List.length_ofFn] at hj
    let i : Fin r := ⟨2 + j, by omega⟩
    have hi : 2 ≤ i.val := Nat.le_add_right 2 j
    apply hk i hi
    simpa only [tail, i, List.getElem_drop, List.getElem_ofFn, Nat.add_comm] using hjv
  have h₀ := habsent (label i₀) (fun i hi => (htail i hi).1)
  have h₁ := habsent (label i₁) (fun i hi => (htail i hi).2)
  have hfirst : label i₀ ∉ label i₁ :: tail := fun h => (List.mem_cons.mp h).elim hpair h₀
  calc
    _ = actualPrimeFineWordMultiplicity (label i₀ :: label i₁ :: tail) :=
      congrArg actualPrimeFineWordMultiplicity (ofFn_eq_marked_word hr label)
    _ = _ := by rw [multiplicity_cons_of_absent _ _ hfirst, multiplicity_cons_of_absent _ _ h₁]

/-- Reciprocal-totient mass of the actual tuples whose raw coefficient
can change within their fine label, including changes in marked-row
membership. Both witnesses have tails in the ordered common carrier. -/
def manuscriptMixedRoughAtomMass {r mesh : ℕ} (hr : 2 ≤ r) (P : CapPlan 5 mesh)
    (left right seed lo hi : ℝ) (N : ℕ) (precision tau : ℝ) : ℝ :=
  let tail (x : Fin r → ℕ) := (List.ofFn x).drop 2
  let cap := Nat.ceil (cutoff N)
  let w := manuscriptBetaCutoff N precision
  let eligible (x : Fin r → ℕ) := tail x <+ roughPrimeUniverse N cap w (cutoff N)
  let coefficient := manuscriptMarkedRoughCoefficient hr P left right seed N precision
  let tuples := actualPrimeBoxTuples N (fun _ : Fin r => lo) (fun _ => hi)
  ∑ x ∈ tuples.filter (fun x => eligible x ∧ ∃ y ∈ tuples, eligible y ∧ ∃ label : Fin r → ℕ,
      (∀ i, x i ∈ actualPrimeFineLabelFinset N tau (label i) ∧
        y i ∈ actualPrimeFineLabelFinset N tau (label i)) ∧ coefficient x ≠ coefficient y),
    ∏ i, 1 / ((x i : ℝ) - 1)

/-- At each fixed rank, the whole-box mixed part costs arbitrarily little
in the actual reciprocal-totient mass. One positive width works for all
fine meshes below it and all sufficiently large targets. -/
theorem exists_manuscriptMixedRoughAtomMass_lt {r mesh : ℕ} (hr : 2 ≤ r) (P : CapPlan 5 mesh)
    (left right seed : ℝ) (hends : left < right) {lo hi : ℝ} (hlo : 0 < lo) (hbox : lo < hi)
    (precision eta : ℝ) (heta : 0 < eta) :
    ∃ tauMax : ℝ, 0 < tauMax ∧ ∀ᶠ N : ℕ in atTop,
      ∀ tau : ℝ, 0 < tau → tau ≤ tauMax →
        manuscriptMixedRoughAtomMass hr P left right seed lo hi N precision tau < eta := by
  let forms := manuscriptAtomWallForms hr mesh
  let heights := manuscriptAtomWallHeights (r := r) P left right seed
  obtain ⟨delta, hd, N₀, hN₀, hmass⟩ := exists_actualPrimeAffineWallStrip_mass_lt hlo hbox
    forms heights (manuscriptAtomWallForms_ne_zero hr mesh) eta heta
  have hr3 : (0 : ℝ) < (r : ℝ) + 3 := by positivity
  refine ⟨delta / ((r : ℝ) + 3), div_pos hd hr3, ?_⟩
  filter_upwards [eventually_ge_atTop N₀] with N hN
  intro tau htau htauMax
  have hN1 : 1 < N := by have := hN₀.trans hN; omega
  have hwidth : ((r : ℝ) + 3) * tau ≤ delta :=
    (le_div_iff₀' hr3).mp htauMax
  refine lt_of_le_of_lt ?_ (hmass N hN)
  unfold manuscriptMixedRoughAtomMass actualPrimeAffineWallStripMass
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro x hx
    obtain ⟨hxBox, hxs, y, _, hys, label, hlabel, hne⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨hxBox, ?_⟩
    by_contra hwall
    exact hne (manuscriptMarkedRoughCoefficient_eq_on_atom hr P left right seed hends hN1
      htau hwidth label x y (fun i => (hlabel i).1) (fun i => (hlabel i).2) hwall
      hxs hys)
  · intro x hx _
    exact actualPrimeBoxWeight_nonneg (Finset.mem_filter.mp hx).1

/-- With the common Euler factor, the mixed cells on the original marked
carrier fit any prescribed reserve in the raw density normalization. -/
theorem exists_manuscriptMixedRoughAtomMass_paid {r mesh : ℕ} (hr : 2 ≤ r) (P : CapPlan 5 mesh)
    (left right seed : ℝ) (hends : left < right) {lo hi : ℝ} (hlo : 0 < lo) (hbox : lo < hi)
    {precision : ℝ} (he : 0 < precision) (he2 : precision ^ 2 ≤ a)
    (reserve : ℝ) (hreserve : 0 < reserve) :
    ∃ tauMax : ℝ, 0 < tauMax ∧ ∀ᶠ N : ℕ in atTop, Even N →
      ∀ tau : ℝ, 0 < tau → tau ≤ tauMax →
        actualSmallEulerProduct N (Nat.ceil (cutoff N)) (manuscriptBetaCutoff N precision) *
          manuscriptMixedRoughAtomMass hr P left right seed lo hi N precision tau ≤
          reserve * singularSeries N / Real.log (N : ℝ) := by
  obtain ⟨C, hC, hEuler⟩ := exists_actualSmallEulerProduct_le_singularSeries_log
  have heSq : 0 < precision ^ 2 := pow_pos he 2
  obtain ⟨tauMax, htauMax, hmass⟩ := exists_manuscriptMixedRoughAtomMass_lt hr P left right seed
    hends hlo hbox precision (reserve * precision ^ 2 / C) (by positivity)
  have hwlim : Tendsto (fun N : ℕ => manuscriptBetaCutoff N precision) atTop atTop :=
    (tendsto_rpow_atTop heSq).comp tendsto_natCast_atTop_atTop
  refine ⟨tauMax, htauMax, ?_⟩
  filter_upwards [hmass, hwlim.eventually (eventually_ge_atTop (4 : ℝ)), eventually_gt_atTop (1 : ℕ)]
    with N hmassN hwN hN
  intro hEven tau htau htau_le
  have hn : (1 : ℝ) < N := by exact_mod_cast hN
  have hp := zero_lt_one.trans hn
  have hwcap : manuscriptBetaCutoff N precision ≤ (Nat.ceil (cutoff N) : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hn.le he2).trans (Nat.le_ceil _)
  have hu := hEuler N _ (zero_lt_one.trans hN) hEven _ hwN hwcap
  rw [manuscriptBetaCutoff, Real.log_rpow hp] at hu
  have hV := (actualSmallEulerProduct_pos N (Nat.ceil (cutoff N))
    (manuscriptBetaCutoff N precision) hEven).le
  calc
    _ ≤ actualSmallEulerProduct N (Nat.ceil (cutoff N)) (manuscriptBetaCutoff N precision) *
        (reserve * precision ^ 2 / C) :=
      mul_le_mul_of_nonneg_left (hmassN tau htau htau_le).le hV
    _ ≤ (C * singularSeries N / (precision ^ 2 * Real.log (N : ℝ))) *
        (reserve * precision ^ 2 / C) := mul_le_mul_of_nonneg_right hu (by positivity)
    _ = _ := by field_simp [hC.ne', heSq.ne', (Real.log_pos hn).ne']

/-- A mixed label has a retained witness, so its rank is bounded by the
actual rough modulus level and the common positive small-prime cutoff. -/
theorem manuscriptMixedRoughAtomMass_eq_zero_of_rank {r mesh N : ℕ} (hr : 2 ≤ r)
    (P : CapPlan 5 mesh) (hP : PlanCeiling P (153 / 256)) (left right seed : ℝ)
    (hseed : seed ≤ 153 / 256) (hN : 1 < N) (lo hi precision tau : ℝ)
    (hbig : (153 / 256 : ℝ) < ((r - 2 : ℕ) : ℝ) * precision ^ 2) :
    manuscriptMixedRoughAtomMass hr P left right seed lo hi N precision tau = 0 := by
  let cap := Nat.ceil (cutoff N)
  let w := manuscriptBetaCutoff N precision
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  have hNp := zero_lt_one.trans hNr
  have hrows (E : ℕ × ℕ → Prop) : manuscriptRows N E ⊆ P5SelectedMaskTransport.sixthSupport N := by
    intro t ht
    exact (Finset.mem_filter.mp ht).1
  have hbound (t : ℕ × ℕ) (ht : t ∈ manuscriptRows N (fun _ => False))
      (xs : List ℕ) (hxs : xs <+ roughPrimeUniverse N cap w (cutoff N))
      (hactive : fixedEvenRoughCoefficient (pairPolicy P left right seed N t) N cap w
        (cutoff N) xs.prod ≠ 0) : (xs.length : ℝ) * precision ^ 2 ≤ 153 / 256 := by
    have hret : xs.prod ∈ fixedEvenRoughSupport (pairPolicy P left right seed N t) N cap w (cutoff N) := by
      by_contra hn
      unfold fixedEvenRoughCoefficient firstExitRetainedCoefficient at hactive
      unfold fixedEvenRoughSupport at hn
      exact hactive (by simp only [if_neg hn, Int.cast_zero])
    have hupper := manuscriptRows_pairPolicy_marked_rough_le P hP left right seed hseed hN ht w hret
    have hpair := (chenY6PrimeSelector_sieve_data (hrows _ ht)).1
    have hxsUpper : (xs.prod : ℝ) ≤ (N : ℝ) ^ (153 / 256 : ℝ) :=
      (show (xs.prod : ℝ) ≤ (((t.1 * t.2) * xs.prod : ℕ) : ℝ) by
        exact_mod_cast Nat.le_mul_of_pos_left xs.prod (zero_lt_one.trans hpair)).trans hupper
    have hprod (ps : List ℕ) (hm : ∀ p ∈ ps, w ≤ (p : ℝ)) :
        (N : ℝ) ^ ((ps.length : ℝ) * precision ^ 2) ≤ (ps.prod : ℝ) := by
      induction ps with
      | nil => simp
      | cons p ps ih =>
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
          Real.rpow_add hNp, List.prod_cons, Nat.cast_mul]
        rw [mul_comm ((N : ℝ) ^ ((ps.length : ℝ) * precision ^ 2))]
        exact mul_le_mul (hm p (List.mem_cons_self ..))
          (ih (fun q hq => hm q (List.mem_cons_of_mem p hq))) (Real.rpow_nonneg hNp.le _)
          (Nat.cast_nonneg _)
    exact (Real.rpow_le_rpow_left_iff hNr).mp
      ((hprod xs (fun p hp => mem_roughPrimeUniverse_lower (hxs.subset hp))).trans hxsUpper)
  have hretainedRank (z : Fin r → ℕ) (hz : (List.ofFn z).drop 2 <+ roughPrimeUniverse N cap w (cutoff N))
      (hnz : manuscriptMarkedRoughCoefficient hr P left right seed N precision z ≠ 0) :
      ((r - 2 : ℕ) : ℝ) * precision ^ 2 ≤ 153 / 256 := by
    have hrow : manuscriptMarkedPair hr z ∈ manuscriptRows N (fun _ => False) := by
      by_contra hn
      exact hnz (by simp only [manuscriptMarkedRoughCoefficient, if_neg hn])
    simp only [manuscriptMarkedRoughCoefficient, if_pos hrow] at hnz
    simpa only [List.length_drop, List.length_ofFn] using hbound _ hrow _ hz hnz
  unfold manuscriptMixedRoughAtomMass
  apply Finset.sum_eq_zero
  intro x hx
  obtain ⟨_, htailX, y, _, htailY, _, _, hne⟩ := Finset.mem_filter.mp hx
  exfalso
  apply not_le_of_gt hbig
  by_cases hzero : manuscriptMarkedRoughCoefficient hr P left right seed N precision x = 0
  · exact hretainedRank y htailY (fun heq => hne (hzero.trans heq.symm))
  · exact hretainedRank x htailX hzero

/-- One fixed mesh pays the mixed-box reserve at all possible ranks of
the actual capped pair policy. Higher ranks have zero mixed mass. -/
theorem exists_manuscriptMixedRoughAtom_rank_sum_paid {mesh : ℕ}
    (P : CapPlan 5 mesh) (hP : PlanCeiling P (153 / 256)) (left right seed : ℝ)
    (hends : left < right) (hseed : seed ≤ 153 / 256) {lo hi : ℝ} (hlo : 0 < lo) (hbox : lo < hi)
    {precision : ℝ} (he : 0 < precision) (he2 : precision ^ 2 ≤ a)
    (reserve : ℝ) (hreserve : 0 < reserve) :
    let J := Nat.ceil ((153 / 256 : ℝ) / precision ^ 2)
    ∃ tauMax : ℝ, 0 < tauMax ∧ ∀ᶠ N : ℕ in atTop, Even N →
      ∀ tau : ℝ, 0 < tau → tau ≤ tauMax →
        (∀ r : ℕ, ∀ hr : 2 ≤ r, 2 + J < r →
          manuscriptMixedRoughAtomMass hr P left right seed lo hi N precision tau = 0) ∧
        (∑ j : Fin (J + 1), actualSmallEulerProduct N (Nat.ceil (cutoff N))
            (manuscriptBetaCutoff N precision) *
          manuscriptMixedRoughAtomMass (r := 2 + j.val) (by omega) P left right seed lo hi N precision tau) ≤
          reserve * singularSeries N / Real.log (N : ℝ) := by
  let J := Nat.ceil ((153 / 256 : ℝ) / precision ^ 2)
  let budget := reserve / (J + 1 : ℝ)
  have hbudget : 0 < budget := by dsimp only [budget]; positivity
  have hrank (j : Fin (J + 1)) := exists_manuscriptMixedRoughAtomMass_paid
    (r := 2 + j.val) (by omega) P left right seed hends hlo hbox he he2 budget hbudget
  choose width hwidth hpaid using hrank
  let widths := (Finset.univ : Finset (Fin (J + 1))).image width
  have hnonempty : widths.Nonempty :=
    ⟨width 0, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩
  let commonWidth := widths.min' hnonempty
  have hcommonPos : 0 < commonWidth := by
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.min'_mem widths hnonempty)
    change 0 < widths.min' hnonempty
    rw [← hj]
    exact hwidth j
  have hcommon (j : Fin (J + 1)) : commonWidth ≤ width j :=
    Finset.min'_le widths _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
  have hpaidAll := eventually_all.mpr hpaid
  refine ⟨commonWidth, hcommonPos, ?_⟩
  filter_upwards [hpaidAll, eventually_gt_atTop (1 : ℕ)] with N hpaidN hN
  intro hEven tau htau htauMax
  refine ⟨?_, ?_⟩
  · intro r hr hbig
    have hceil : (153 / 256 : ℝ) / precision ^ 2 ≤ (J : ℝ) := Nat.le_ceil _
    have hlt : (J : ℝ) < ((r - 2 : ℕ) : ℝ) := by exact_mod_cast (show J < r - 2 by omega)
    exact manuscriptMixedRoughAtomMass_eq_zero_of_rank hr P hP left right seed hseed hN
      lo hi precision tau ((div_lt_iff₀ (pow_pos he 2)).mp (hceil.trans_lt hlt))
  · have hNr : (1 : ℝ) < N := by exact_mod_cast hN
    have hJ : 0 < (J + 1 : ℝ) := by positivity
    calc
      _ ≤ ∑ _ : Fin (J + 1), budget * singularSeries N / Real.log (N : ℝ) :=
        Finset.sum_le_sum (fun j _ => hpaidN j hEven tau htau (htauMax.trans (hcommon j)))
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_add, Nat.cast_one, budget]
        field_simp [hJ.ne', (Real.log_pos hNr).ne']

end
end ImbalancedChen.P5U6CausalLevelGeometry
