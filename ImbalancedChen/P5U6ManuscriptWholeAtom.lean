import ImbalancedChen.P5U6ManuscriptAdmission
import ImbalancedChen.P5OriginalStartsRoundingWalls
import ImbalancedChen.ActualPrimeDisjointLabelProducts

/-! The raw sixth-row coefficient on a fixed fine atom away from the
original finite cap-lookup and cube walls. The two marked primes belong
to the full word whose labels determine the wall test. -/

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
  (compactPolicyWallForms compactPolicyWallHeights compactPolicyWallForms_ne_zero
    compact_pair_continuation_stable)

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
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  have hlogBounds (z : Fin r → ℕ) (hz : ∀ i, z i ∈ actualPrimeFineLabelFinset N tau (label i))
      (i : Fin r) :
      tau * label i ≤ actualPrimeTupleLog N z i ∧
        actualPrimeTupleLog N z i < tau * ((label i : ℝ) + 1) := by
    have hpow := actualPrimeTupleLog_rpow hN z
      (fun j => (mem_actualPrimeFineLabelFinset.mp (hz j)).1.pos) i
    have hmem := mem_actualPrimeFineLabelFinset.mp (hz i)
    refine ⟨(Real.rpow_le_rpow_left_iff hNr).mp ?_, (Real.rpow_lt_rpow_left_iff hNr).mp ?_⟩
    · rw [hpow]; exact hmem.2.2.1
    · rw [hpow]; exact hmem.2.2.2
  have hclose (i : Fin r) : |actualPrimeTupleLog N x i - actualPrimeTupleLog N y i| ≤ tau := by
    have hb := hlogBounds x hx i
    have hc := hlogBounds y hy i
    exact abs_le.mpr ⟨by linarith only [hb.1, hc.2], by linarith only [hb.2, hc.1]⟩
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

/-- Reciprocal-totient mass of the actual tuples whose raw coefficient
can change within their fine label. Each witness satisfies the original
marked-row gate and has its tail in the ordered common rough carrier. -/
def manuscriptMixedRoughAtomMass {r mesh : ℕ} (hr : 2 ≤ r) (P : CapPlan 5 mesh)
    (left right seed lo hi : ℝ) (N : ℕ) (precision tau : ℝ) : ℝ :=
  let pair (x : Fin r → ℕ) := (x ⟨1, by omega⟩, x ⟨0, by omega⟩)
  let tail (x : Fin r → ℕ) := (List.ofFn x).drop 2
  let cap := Nat.ceil (cutoff N)
  let w := manuscriptBetaCutoff N precision
  let eligible (x : Fin r → ℕ) := pair x ∈ manuscriptRows N (fun _ => False) ∧
    tail x <+ roughPrimeUniverse N cap w (cutoff N)
  let coefficient (x : Fin r → ℕ) :=
    fixedEvenRoughCoefficient (pairPolicy P left right seed N (pair x)) N cap w (cutoff N) (tail x).prod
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
  let forms := compactPolicyWallForms r mesh
  let heights := compactPolicyWallHeights (r := r) P left right seed
  obtain ⟨delta, hd, N₀, hN₀, hmass⟩ := exists_actualPrimeAffineWallStrip_mass_lt hlo hbox
    forms heights compactPolicyWallForms_ne_zero eta heta
  have hr3 : (0 : ℝ) < (r : ℝ) + 3 := by positivity
  refine ⟨delta / ((r : ℝ) + 3), div_pos hd hr3, ?_⟩
  filter_upwards [eventually_ge_atTop N₀] with N hN
  intro tau htau htauMax
  have hN1 : 1 < N := by have := hN₀.trans hN; omega
  have hwidth : ((r : ℝ) + 3) * tau ≤ delta :=
    (le_div_iff₀' hr3).mp htauMax
  let pair (x : Fin r → ℕ) := (x ⟨1, by omega⟩, x ⟨0, by omega⟩)
  have hword (x : Fin r → ℕ) : List.ofFn x = (pair x).2 :: (pair x).1 :: (List.ofFn x).drop 2 := by
    have htake : (List.ofFn x).take 2 = [(pair x).2, (pair x).1] := by
      apply List.ext_getElem
      · simp [Nat.min_eq_left hr]
      · intro i hi hi'
        have hi2 : i < 2 := by simpa using hi'
        interval_cases i <;> simp [pair]
    calc
      _ = (List.ofFn x).take 2 ++ (List.ofFn x).drop 2 := (List.take_append_drop ..).symm
      _ = _ := by rw [htake]; rfl
  refine lt_of_le_of_lt ?_ (hmass N hN)
  unfold manuscriptMixedRoughAtomMass actualPrimeAffineWallStripMass
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro x hx
    obtain ⟨hxBox, ⟨_, hxs⟩, y, _, ⟨_, hys⟩, label, hlabel, hne⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨hxBox, ?_⟩
    by_contra hwall
    exact hne (manuscript_pairPolicy_rough_coefficient_eq_on_atom P left right seed hends hN1
      htau hwidth label x y (fun i => (hlabel i).1) (fun i => (hlabel i).2) hwall
      (pair x) (pair y) _ _ (hword x) (hword y) hxs hys)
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
  unfold manuscriptMixedRoughAtomMass
  apply Finset.sum_eq_zero
  intro x hx
  obtain ⟨_, ⟨hrowX, htailX⟩, y, _, ⟨hrowY, htailY⟩, _, _, hne⟩ := Finset.mem_filter.mp hx
  have hlen (z : Fin r → ℕ) : ((List.ofFn z).drop 2).length = r - 2 := by simp
  exfalso
  apply not_le_of_gt hbig
  by_cases hzero : fixedEvenRoughCoefficient
      (pairPolicy P left right seed N (x ⟨1, by omega⟩, x ⟨0, by omega⟩)) N cap w (cutoff N)
      ((List.ofFn x).drop 2).prod = 0
  · have hy : fixedEvenRoughCoefficient
        (pairPolicy P left right seed N (y ⟨1, by omega⟩, y ⟨0, by omega⟩)) N cap w (cutoff N)
        ((List.ofFn y).drop 2).prod ≠ 0 := fun heq => hne (hzero.trans heq.symm)
    simpa only [hlen] using hbound _ hrowY _ htailY hy
  · simpa only [hlen] using hbound _ hrowX _ htailX hzero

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
