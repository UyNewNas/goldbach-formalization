import ImbalancedChen.P5U6ManuscriptAdmission
import ImbalancedChen.FirstExitFrontierInvariants
import ImbalancedChen.OrdinaryRosserContinuation
import ImbalancedChen.ActualRosserResidualDensity

/-! The first actual Buchstab step of the unrestricted sixth-row density.
The upper continuations are the branches of the same retained-coefficient
tree. The W seed is a slice of those branches with the literal residual
level and integer history. -/

namespace ImbalancedChen.P5U6CausalLevelGeometry

noncomputable section

open scoped Classical List BigOperators
open Set Filter
open MathlibNt.SieveTheory (suzukiContinuousLowerFactor)
open OriginalU2CoupledRecurrenceSourceOnly (L)
open Part5OriginalUpsilon5CausalDictionary (adoptedH248Floor)
open P5CausalPrimeCorrectionPayment (cutoff)
open P5SelectedMaskTransport (sixthSupport)
open P2EnhancedLowerPrimeChildCarriers
  (singleChildren mem_singleChildren singleDomain physicalPrime parentProduct
    residualLevel buchstabArgument)
open P5OriginalActionMassBound (buchstabLowerDomain)

private theorem polynomial_mul_mass {α : Type*}
    (retained : Bool → List α → Bool) (h : α → ℝ) (k m : ℝ)
    (pre : List α) (positive : Bool) (ps : List α) :
    firstExitRetainedPolynomial retained h pre positive (k * m) ps =
      k * firstExitRetainedPolynomial retained h pre positive m ps := by
  induction ps generalizing m pre positive with
  | nil => cases positive <;> simp [firstExitRetainedPolynomial]
  | cons p ps ih =>
    simp only [firstExitRetainedPolynomial, mul_assoc k, ih, mul_add]
    split_ifs <;> simp

private def firstUpperPolynomial (retain : List ℕ → Bool) (q : ℕ) (ps : List ℕ) : ℝ :=
  -firstExitRetainedPolynomial (evenFirstExitPolicy retain)
    (fun p : ℕ => 1 / ((p : ℝ) - 1)) [q] false 1 ps

private theorem lower_polynomial_eq_first_upper_sum (retain : List ℕ → Bool)
    (ps : List ℕ) (hsort : ps.Pairwise (· > ·)) :
    evenFirstExitRetainedPolynomial retain (fun p : ℕ => 1 / ((p : ℝ) - 1)) ps =
      1 - ∑ q ∈ ps.toFinset, firstUpperPolynomial retain q (ps.filter (fun p => p < q)) /
        ((q : ℝ) - 1) := by
  induction ps with
  | nil => simp [evenFirstExitRetainedPolynomial, firstExitRetainedPolynomial]
  | cons p ps ih =>
    obtain ⟨hp, hs⟩ := List.pairwise_cons.mp hsort
    have hpNot : p ∉ ps.toFinset := fun h => (lt_irrefl p) (hp p (List.mem_toFinset.mp h))
    have hpFull : (p :: ps).filter (fun q => q < p) = ps := by
      simp only [List.filter_cons, lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact List.filter_eq_self.mpr (fun q hq => decide_eq_true (hp q hq))
    have htail : ∀ q ∈ ps.toFinset, (p :: ps).filter (fun r => r < q) = ps.filter (fun r => r < q) :=
      fun q hq => by simp [not_lt_of_gt (hp q (List.mem_toFinset.mp hq))]
    rw [List.toFinset_cons, Finset.sum_insert hpNot, hpFull]
    rw [show (∑ q ∈ ps.toFinset, firstUpperPolynomial retain q
          ((p :: ps).filter (fun r => r < q)) / ((q : ℝ) - 1)) =
        ∑ q ∈ ps.toFinset, firstUpperPolynomial retain q
          (ps.filter (fun r => r < q)) / ((q : ℝ) - 1) from
      Finset.sum_congr rfl (fun q hq => by rw [htail q hq])]
    rw [add_comm, ← sub_sub, ← ih hs]
    simp only [evenFirstExitRetainedPolynomial, firstExitRetainedPolynomial, Bool.not_true,
      evenFirstExitPolicy_odd, if_true]
    rw [show (1 : ℝ) * (1 / ((p : ℝ) - 1)) = (1 / ((p : ℝ) - 1)) * 1 by ring,
      polynomial_mul_mass]
    unfold firstUpperPolynomial
    ring

/-- The upper child uses the same retained decisions and the strict
carrier below its actual third prime. Its local mass starts at one. -/
def manuscriptBuchstabUpperDensity (N : ℕ) (retain : List ℕ → Bool) (q : ℕ) : ℝ :=
  firstUpperPolynomial retain q (roughPrimeUniverse N (Nat.ceil (cutoff N)) 0 (q : ℝ))

def manuscriptBuchstabPrimes (N : ℕ) : Finset ℕ :=
  (roughPrimeUniverse N (Nat.ceil (cutoff N)) 0 (cutoff N)).toFinset

theorem manuscriptRawDensity_eq_buchstab_upper (N : ℕ) (retain : List ℕ → Bool) :
    manuscriptRawDensity N retain =
      1 - ∑ q ∈ manuscriptBuchstabPrimes N,
        manuscriptBuchstabUpperDensity N retain q / ((q : ℝ) - 1) := by
  unfold manuscriptRawDensity
  rw [← evenFirstExitRetainedPolynomial_eq_fixedEvenRoughDensity,
    lower_polynomial_eq_first_upper_sum _ _ (roughPrimeUniverse_pairwise_gt _ _ _ _)]
  congr 1
  apply Finset.sum_congr rfl
  intro q hq
  rw [roughPrimeUniverse_filter_lt_eq _ _ _ _ _
    (mem_roughPrimeUniverse_upper (List.mem_toFinset.mp hq)).le]
  rfl

/-- The actual seed primes on which the proved W action permissions apply. -/
def manuscriptWSeedPrimes (N : ℕ) (t : ℕ × ℕ) : Finset ℕ :=
  let x := currentChenUpsilon6LogCoordinates N t
  let Q := manuscriptPrimeLevel N t
  let old := [t.2, t.1]
  ((singleChildren (.buchstab false (argument x)) N Q old (x 0)).filter
    (fun q => buchstabArgument Q old q.val ≤ 11 / 5)).map Fin.valEmbedding

theorem manuscriptWSeedPrimes_subset {N : ℕ} (hN : 1 < N) {E : ℕ × ℕ → Prop}
    {t : ℕ × ℕ} (ht : t ∈ manuscriptRows N E) :
    manuscriptWSeedPrimes N t ⊆ manuscriptBuchstabPrimes N := by
  intro q hq
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hq
  obtain ⟨hs, hseed⟩ := Finset.mem_filter.mp hj
  have hlt := (manuscriptSeedChild_of_actual_prime hN ht hs hseed).2.2.2
  obtain ⟨⟨hp, hcop⟩, _⟩ := mem_singleChildren.mp hs
  have hNreal : (1 : ℝ) < N := by exact_mod_cast hN
  have hpow := actualPrimeTupleLog_rpow hN (fun _ : Fin 1 => j.val) (fun _ => hp.pos) 0
  change (N : ℝ) ^ physicalPrime N j.val = j.val at hpow
  apply List.mem_toFinset.mpr
  apply (mem_roughPrimeUniverse_iff_of_cutoff_le_cap (Nat.le_ceil _)).mpr
  refine ⟨hp, hp.coprime_iff_not_dvd.mp (Nat.coprime_mul_iff_right.mp hcop).1,
    Nat.cast_nonneg _, ?_⟩
  change (j.val : ℝ) < (N : ℝ) ^ a
  rw [← hpow]
  exact Real.rpow_lt_rpow_of_exponent_lt hNreal hlt

/-- The short seed slice of the raw tree is precisely the original
arithmetic Buchstab child carrier restricted at (11/5). -/
theorem manuscriptWSeedPrimes_eq_filter {N : ℕ} (hN : 1 < N) {E : ℕ × ℕ → Prop}
    {t : ℕ × ℕ} (ht : t ∈ manuscriptRows N E) :
    let Q := manuscriptPrimeLevel N t
    let old := [t.2, t.1]
    manuscriptWSeedPrimes N t = (manuscriptBuchstabPrimes N).filter
      (fun q => buchstabArgument Q old q ≤ 11 / 5) := by
  dsimp only
  let x := currentChenUpsilon6LogCoordinates N t
  let R := residual x
  let Q := manuscriptPrimeLevel N t
  let old := [t.2, t.1]
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  have hNp := zero_lt_one.trans hNr
  have hlog := Real.log_pos hNr
  have ha : (0 : ℝ) < a := by norm_num [a]
  have hR : 2 * a ≤ R := (manuscriptRows_residual_bounds hN ht).1
  have hs : 2 ≤ argument x := (manuscriptRows_mem_domain hN ht).2
  have hx0 : a ≤ x 0 := (mem_currentChenUpsilon6LogRectangle.mp
    (manuscriptRows_mem_domain hN ht).1).1
  have hQ : residualLevel Q old = (N : ℝ) ^ R := manuscriptPrimeResidualLevel hN ht
  ext q
  constructor
  · intro hq
    refine Finset.mem_filter.mpr ⟨manuscriptWSeedPrimes_subset hN ht hq, ?_⟩
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hq
    exact (Finset.mem_filter.mp hj).2
  · intro hq
    obtain ⟨hraw, hseed⟩ := Finset.mem_filter.mp hq
    obtain ⟨hp, hNdiv, _, hqa⟩ :=
      (mem_roughPrimeUniverse_iff_of_cutoff_le_cap (Nat.le_ceil _)).mp (List.mem_toFinset.mp hraw)
    have hqa' : (q : ℝ) < (N : ℝ) ^ a := hqa
    have hcutN : (N : ℝ) ^ a < (N : ℝ) := by
      simpa only [Real.rpow_one] using
        Real.rpow_lt_rpow_of_exponent_lt hNr (show a < 1 by norm_num [a])
    have hqN : q < N := by exact_mod_cast hqa'.trans hcutN
    let j : Fin (N + 1) := ⟨q, Nat.lt_succ_of_lt hqN⟩
    have hqpos : (0 : ℝ) < q := by exact_mod_cast hp.pos
    have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
    have hlogqa := Real.log_lt_log hqpos hqa'
    rw [Real.log_rpow hNp] at hlogqa
    have hphys : physicalPrime N q < a := (div_lt_iff₀ hlog).mpr (by linarith only [hlogqa])
    have hselect := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2
    obtain ⟨ht1, ht2⟩ := Finset.mem_product.mp
      (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
    have hp1 := (mem_chenAdditivePrimeCarrier.mp ht1).2.1
    have hp2 := (mem_chenAdditivePrimeCarrier.mp ht2).2.1
    have hlt1 : q < t.1 := by exact_mod_cast hqa.trans_le hselect.1
    have horder : t.1 < t.2 := by exact_mod_cast hselect.2.1.trans_le hselect.2.2.1
    have hlt2 := hlt1.trans horder
    have hc1 := (hp1.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hp.pos hlt1)).symm
    have hc2 := (hp2.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hp.pos hlt2)).symm
    have hcPair : q.Coprime (t.2 * t.1) := hc2.mul_right hc1
    have hc : q.Coprime (N * parentProduct old) :=
      (hp.coprime_iff_not_dvd.mpr hNdiv).mul_right (by simpa [old, parentProduct] using hcPair)
    have harg : argument x - 1 ≤ buchstabArgument Q old q := by
      have h1 := mul_le_mul_of_nonneg_left hlogqa.le
        (show 0 ≤ argument x by linarith only [hs])
      have hmul : argument x * (Real.log (N : ℝ) * a) = Real.log (N : ℝ) * R := by
        change residual x / a * (Real.log (N : ℝ) * a) = Real.log (N : ℝ) * residual x
        field_simp [ha.ne']
      rw [mul_comm a (Real.log (N : ℝ)), hmul] at h1
      unfold buchstabArgument
      rw [hQ, Real.log_rpow hNp]
      exact (le_div_iff₀ hlogq).mpr (by linarith only [h1])
    have hqR : (q : ℝ) < residualLevel Q old := by
      rw [hQ]
      exact hqa'.trans_le (Real.rpow_le_rpow_of_exponent_le hNr.le (by linarith only [hR, ha]))
    have hmark := manuscriptSeedParentWindow hN ht
    have hpProd : (0 : ℝ) < parentProduct old := by exact_mod_cast hmark.2.1
    have htotal : ((parentProduct old * q : ℕ) : ℝ) < Q := by
      rw [Nat.cast_mul, mul_comm]
      exact (lt_div_iff₀ hpProd).mp hqR
    have hchild : j ∈ singleChildren (.buchstab false (argument x)) N Q old (x 0) :=
      mem_singleChildren.mpr ⟨⟨hp, hc⟩, hmark, ⟨hs, harg, hseed.trans (by norm_num)⟩,
        hphys.trans_le hx0, htotal⟩
    exact Finset.mem_map.mpr ⟨j, Finset.mem_filter.mpr ⟨hchild, hseed⟩, rfl⟩

private def ordinaryRetain (D : ℝ) : List ℕ → Bool :=
  ordinaryParityRosserPolicy true D true

private theorem ordinaryRetain_eq (D : ℝ) :
    evenFirstExitPolicy (ordinaryRetain D) = ordinaryParityRosserPolicy true D := by
  funext positive pre
  cases positive <;> simp [evenFirstExitPolicy, ordinaryRetain]

private theorem ordinary_root (N : ℕ) {D : ℝ} (hD : 1 < D) (hzD : cutoff N ≤ D) :
    manuscriptRawDensity N (ordinaryRetain D) =
      actualSmallRosserMinusDensity N (Nat.ceil (cutoff N)) (cutoff N) D := by
  rw [manuscriptRawDensity, ← evenFirstExitRetainedPolynomial_eq_fixedEvenRoughDensity]
  unfold evenFirstExitRetainedPolynomial
  rw [ordinaryRetain_eq, firstExitRetainedPolynomial_ordinaryParityRosser_eq_actualDensity
    _ _ _ _ _ hD (fun _ => hzD), if_pos rfl]

private theorem ordinary_child (N : ℕ) {D : ℝ} {q : ℕ} (hq : q.Prime) (hqD : (q : ℝ) < D) :
    manuscriptBuchstabUpperDensity N (ordinaryRetain D) q =
      actualSmallRosserPlusDensity N (Nat.ceil (cutoff N)) (q : ℝ) (D / (q : ℝ)) := by
  have hadm : ordinaryRosserPrefixAdmissible true D [q] := by
    have hfilter : ({q} : Finset ℕ).filter (fun p => q ≤ p) = {q} := by
      apply Finset.filter_eq_self.mpr
      intro p hp
      simpa only [Finset.mem_singleton.mp hp] using le_rfl (a := q)
    simp [ordinaryRosserPrefixAdmissible, MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser.LowerAdmissibleSet,
      hqD, hfilter]
  unfold manuscriptBuchstabUpperDensity firstUpperPolynomial
  rw [ordinaryRetain_eq, firstExitRetainedPolynomial_ordinaryParityRosser_continuation_actualDensity
    _ _ _ _ _ _ hadm (by simp) (by simpa using (show (0 : ℝ) < q by exact_mod_cast hq.pos))
    (by simp) (by simp) false 1 (by norm_num [evenListLength])]
  simp [ordinaryRosserResidualLower]

/-- Exact raw improvement relative to the ordinary lower density at the
same row's residual level. A smaller upper continuation contributes with
its actual positive reciprocal-totient prime weight. -/
theorem manuscriptRawDensity_sub_ordinary_eq_buchstab {N : ℕ} (hN : 1 < N)
    {E : ℕ × ℕ → Prop} {t : ℕ × ℕ} (ht : t ∈ manuscriptRows N E) (retain : List ℕ → Bool) :
    let D := residualLevel (manuscriptPrimeLevel N t) [t.2, t.1]
    manuscriptRawDensity N retain -
        actualSmallRosserMinusDensity N (Nat.ceil (cutoff N)) (cutoff N) D =
      ∑ q ∈ manuscriptBuchstabPrimes N,
        (actualSmallRosserPlusDensity N (Nat.ceil (cutoff N)) (q : ℝ) (D / (q : ℝ)) -
          manuscriptBuchstabUpperDensity N retain q) / ((q : ℝ) - 1) := by
  dsimp only
  let D := residualLevel (manuscriptPrimeLevel N t) [t.2, t.1]
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  have hR := (manuscriptRows_residual_bounds hN ht).1
  have ha : (0 : ℝ) < a := by norm_num [a]
  have hDpow : D = (N : ℝ) ^ residual (currentChenUpsilon6LogCoordinates N t) :=
    manuscriptPrimeResidualLevel hN ht
  have hD : 1 < D := by
    rw [hDpow]
    exact Real.one_lt_rpow hNr (by linarith only [ha, hR])
  have hzD : cutoff N ≤ D := by
    rw [hDpow]
    change (N : ℝ) ^ a ≤ (N : ℝ) ^ residual (currentChenUpsilon6LogCoordinates N t)
    exact Real.rpow_le_rpow_of_exponent_le hNr.le (by linarith only [ha, hR])
  rw [← ordinary_root N hD hzD, manuscriptRawDensity_eq_buchstab_upper,
    manuscriptRawDensity_eq_buchstab_upper]
  rw [show ∀ A C : ℝ, (1 - A) - (1 - C) = C - A by intros; ring, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro q hq
  have hp := List.mem_toFinset.mp hq
  rw [ordinary_child N (mem_roughPrimeUniverse_prime hp)
    ((mem_roughPrimeUniverse_upper hp).trans_le hzD), sub_div]

private def ordinaryRowDensity (N : ℕ) (t : ℕ × ℕ) : ℝ :=
  let D := residualLevel (manuscriptPrimeLevel N t) [t.2, t.1]
  actualSmallRosserMinusDensity N (Nat.ceil (cutoff N)) (cutoff N) D

def manuscriptOrdinaryRowProfile (N : ℕ) (t : ℕ × ℕ) : ℝ :=
  let x := currentChenUpsilon6LogCoordinates N t
  4 * L (argument x) / residual x

def manuscriptBuchstabGain (N : ℕ) (t : ℕ × ℕ) (retain : List ℕ → Bool) (q : ℕ) : ℝ :=
  let D := residualLevel (manuscriptPrimeLevel N t) [t.2, t.1]
  (actualSmallRosserPlusDensity N (Nat.ceil (cutoff N)) (q : ℝ) (D / (q : ℝ)) -
    manuscriptBuchstabUpperDensity N retain q) / ((q : ℝ) - 1)

private theorem ordinaryRowDensity_eventually_ge (eta : ℝ) (heta : 0 < eta) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ (E : ℕ × ℕ → Prop) (t : ℕ × ℕ),
      t ∈ manuscriptRows N E →
      (manuscriptOrdinaryRowProfile N t - eta) * (singularSeries N / Real.log (N : ℝ)) ≤
        ordinaryRowDensity N t := by
  let K : Set (ℝ × ℝ) := {a} ×ˢ Icc 2 5
  have ha : (0 : ℝ) < a := by norm_num [a]
  have hK : IsCompact K := isCompact_singleton.prod isCompact_Icc
  have hparam (w : ℝ × ℝ) (hw : w ∈ K) : 0 < w.1 ∧ 2 ≤ w.2 := by
    obtain ⟨h₁, h₂⟩ := (Set.mem_prod.mp hw)
    exact ⟨(Set.mem_singleton_iff.mp h₁).symm ▸ ha, h₂.1⟩
  obtain ⟨N₀, hN₀, hlimit⟩ := exists_actualSmallRosserMinusDensity_compact_normalized_threshold
    K hK hparam eta heta
  filter_upwards [eventually_ge_atTop N₀] with N hN
  intro hEven E t ht
  have hN1 : 1 < N := by omega
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN1
  let x := currentChenUpsilon6LogCoordinates N t
  have hs := manuscriptAdoptedDomain_argument_mem (manuscriptRows_mem_domain hN1 ht)
  have hR : 0 < residual x := (mul_pos (by norm_num : (0 : ℝ) < 2) ha).trans_le
    (manuscriptRows_residual_bounds hN1 ht).1
  have hD : argument x * a = residual x := div_mul_cancel₀ _ ha.ne'
  have hmem : (a, argument x) ∈ K := ⟨rfl, hs⟩
  have hlimit' := hlimit N hN hEven (a, argument x) hmem (Nat.ceil (cutoff N)) (Nat.le_ceil _)
  dsimp only at hlimit'
  rw [hD, ← manuscriptPrimeResidualLevel hN1 ht] at hlimit'
  have hfactor (s : ℝ) :
      (2 * Real.exp (-Real.eulerMascheroniConstant) / a) * suzukiContinuousLowerFactor s =
        (4 / a) * OriginalU2CoupledRecurrenceSourceOnly.lower s := by
    rw [OriginalU2CoupledRecurrenceSourceOnly.lower_source, Real.exp_neg,
      suzukiContinuousLowerFactor, MathlibNt.SieveTheory.suzukiContinuousLowerTail]
    unfold OriginalU2CoupledRecurrenceSourceOnly.A
    field_simp [ha.ne', Real.exp_ne_zero]
    ring
  rw [hfactor] at hlimit'
  have hprof : manuscriptOrdinaryRowProfile N t = (4 / a) * OriginalU2CoupledRecurrenceSourceOnly.lower
      (argument x) := by
    change 4 * (argument x * OriginalU2CoupledRecurrenceSourceOnly.lower (argument x)) /
      residual x = _
    rw [← hD]
    have harg : argument x ≠ 0 := ne_of_gt ((by norm_num : (0 : ℝ) < 2).trans_le hs.1)
    field_simp [ha.ne', harg]
  rw [← hprof] at hlimit'
  change |ordinaryRowDensity N t * Real.log (N : ℝ) / singularSeries N -
    manuscriptOrdinaryRowProfile N t| < eta at hlimit'
  have hpos : 0 < singularSeries N / Real.log (N : ℝ) :=
    div_pos (singularSeries_pos N) (Real.log_pos hNr)
  have hl := (abs_lt.mp hlimit').1
  have hf : (manuscriptOrdinaryRowProfile N t - eta) <
      ordinaryRowDensity N t / (singularSeries N / Real.log (N : ℝ)) := by
    rw [div_div_eq_mul_div]
    linarith only [hl]
  exact ((lt_div_iff₀ hpos).mp hf).le

/-- In the original reciprocal-totient average, the ordinary part of the
raw supplier is paid uniformly. The remaining gains retain the actual
upper-branch differences, in the W seed and its complement. -/
theorem eventually_manuscriptRawDensity_ge_ordinary_add_buchstab
    (eta : ℝ) (heta : 0 < eta) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ (E : ℕ × ℕ → Prop) (policy : (ℕ × ℕ) → List ℕ → Bool),
      let rows := manuscriptRows N E
      let s := singularSeries N / Real.log (N : ℝ)
      s * (∑ t ∈ rows, (manuscriptOrdinaryRowProfile N t - eta) / (Nat.totient (t.1 * t.2) : ℝ)) +
        (∑ t ∈ rows, (∑ q ∈ manuscriptWSeedPrimes N t, manuscriptBuchstabGain N t (policy t) q) /
          (Nat.totient (t.1 * t.2) : ℝ)) +
        (∑ t ∈ rows, (∑ q ∈ manuscriptBuchstabPrimes N \ manuscriptWSeedPrimes N t,
          manuscriptBuchstabGain N t (policy t) q) / (Nat.totient (t.1 * t.2) : ℝ)) ≤
      ∑ t ∈ rows, manuscriptRawDensity N (policy t) / (Nat.totient (t.1 * t.2) : ℝ) := by
  filter_upwards [eventually_gt_atTop (1 : ℕ), ordinaryRowDensity_eventually_ge eta heta] with N hN hbase
  intro hEven E policy
  dsimp only
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro t ht
  let gain := manuscriptBuchstabGain N t (policy t)
  let S := manuscriptWSeedPrimes N t
  let T := manuscriptBuchstabPrimes N
  let v : ℝ := Nat.totient (t.1 * t.2)
  let s := singularSeries N / Real.log (N : ℝ)
  have hsplit : (∑ q ∈ S, gain q) + ∑ q ∈ T \ S, gain q = ∑ q ∈ T, gain q := by
    rw [add_comm]
    exact Finset.sum_sdiff (manuscriptWSeedPrimes_subset hN ht)
  have hraw : manuscriptRawDensity N (policy t) - ordinaryRowDensity N t =
      ∑ q ∈ T, gain q := manuscriptRawDensity_sub_ordinary_eq_buchstab hN ht (policy t)
  change s * ((manuscriptOrdinaryRowProfile N t - eta) / v) + (∑ q ∈ S, gain q) / v +
    (∑ q ∈ T \ S, gain q) / v ≤ manuscriptRawDensity N (policy t) / v
  rw [← mul_div_assoc, ← add_div, ← add_div, add_assoc, hsplit, ← hraw]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have h := hbase hEven E t ht
  change (manuscriptOrdinaryRowProfile N t - eta) * s ≤ ordinaryRowDensity N t at h
  rw [mul_comm s]
  linarith only [h]

/-- The raw-density conjunct of the sixth supplier follows from the
adopted H248 increment alone, measured on the same actual upper
continuations. The ordinary comparison and the enhancement each use
half of the original density tolerance. -/
theorem eventually_manuscriptRawDensity_ge_H248_of_buchstab_gain
    (eta : ℝ) (heta : 0 < eta) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ policy : (ℕ × ℕ) → List ℕ → Bool,
      let rows := manuscriptRows N (fun _ => False)
      let s := singularSeries N / Real.log (N : ℝ)
      let correction := fun t : ℕ × ℕ =>
        let x := currentChenUpsilon6LogCoordinates N t
        4 * adoptedH248Floor (argument x) / residual x
      let H := ∑ t ∈ rows, correction t / (Nat.totient (t.1 * t.2) : ℝ)
      let G := (∑ t ∈ rows, (∑ q ∈ manuscriptWSeedPrimes N t,
          manuscriptBuchstabGain N t (policy t) q) / (Nat.totient (t.1 * t.2) : ℝ)) +
        (∑ t ∈ rows, (∑ q ∈ manuscriptBuchstabPrimes N \ manuscriptWSeedPrimes N t,
          manuscriptBuchstabGain N t (policy t) q) / (Nat.totient (t.1 * t.2) : ℝ))
      (H - (eta / 2) * manuscriptMass N) * s ≤ G →
      (manuscriptPrimeHarmonic N - eta * manuscriptMass N) * s ≤
        ∑ t ∈ rows, manuscriptRawDensity N (policy t) / (Nat.totient (t.1 * t.2) : ℝ) := by
  filter_upwards [eventually_gt_atTop (1 : ℕ),
    eventually_manuscriptRawDensity_ge_ordinary_add_buchstab (eta / 2) (half_pos heta)]
    with N hN hbase
  intro he policy
  dsimp only
  intro hgain
  let rows := manuscriptRows N (fun _ => False)
  let v := fun t : ℕ × ℕ => (Nat.totient (t.1 * t.2) : ℝ)
  let correction := fun t : ℕ × ℕ =>
    let x := currentChenUpsilon6LogCoordinates N t
    4 * adoptedH248Floor (argument x) / residual x
  let C := ∑ t ∈ rows, manuscriptOrdinaryRowProfile N t / v t
  let H := ∑ t ∈ rows, correction t / v t
  let s := singularSeries N / Real.log (N : ℝ)
  have hmass : (∑ t ∈ rows, (manuscriptOrdinaryRowProfile N t - eta / 2) / v t) =
      C - (eta / 2) * manuscriptMass N := by
    simp only [C, manuscriptMass, rows, v, sub_div, Finset.sum_sub_distrib, Finset.mul_sum,
      mul_one_div]
  have hsum : manuscriptPrimeHarmonic N = C + H := by
    rw [manuscriptPrimeHarmonic_eq_rows hN]
    change _ = (∑ t ∈ rows, manuscriptOrdinaryRowProfile N t / v t) +
      ∑ t ∈ rows, correction t / v t
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _
    dsimp only [manuscriptRowCoefficient, manuscriptOrdinaryRowProfile, correction, v]
    ring
  have hbase' := hbase he (fun _ => False) policy
  dsimp only at hbase'
  change (H - (eta / 2) * manuscriptMass N) * s ≤ _ at hgain
  change s * (∑ t ∈ rows, (manuscriptOrdinaryRowProfile N t - eta / 2) / v t) + _ + _ ≤
    ∑ t ∈ rows, manuscriptRawDensity N (policy t) / v t at hbase'
  rw [hmass] at hbase'
  rw [hsum]
  change (C + H - eta * manuscriptMass N) * s ≤ _
  linarith only [hbase', hgain]

end

end ImbalancedChen.P5U6CausalLevelGeometry
