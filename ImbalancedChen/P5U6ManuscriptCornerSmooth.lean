import ImbalancedChen.P5U6ManuscriptCornerGeometry
import ImbalancedChen.P4BSmoothGateUpperStep
import ImbalancedChen.Part3OriginalDyadicChartPartition

/-! Smooth positive outer cutoffs on the original unpaired D5- labels. -/

namespace ImbalancedChen.P5U6CausalLevelGeometry

noncomputable section

open Finset Filter P4B
open scoped Classical BigOperators ContDiff
open P2EnhancedLowerPrimeChildCarriers (physicalPrime)

private def cornerHead {r : ℕ} {α : Type*} (x : Fin (5 + r) → α) (i : Fin 5) : α :=
  x (Fin.castAdd r i)

private def cornerTail {r : ℕ} {α : Type*} (x : Fin (5 + r) → α) (i : Fin r) : α :=
  x (Fin.natAdd 5 i)

private def cornerPlane {r : ℕ} (branch : Bool) (x : Fin (5 + r) → ℝ) : ℝ :=
  if branch then 57 / 64 - 5 / 2 * cornerHead x 1 - cornerHead x 0
  else 1 / 2 - cornerHead x 1 / 2 - cornerHead x 0

private def cornerMargins {r : ℕ} (branch : Bool) (x : Fin (5 + r) → ℝ) (i : Fin 12) : ℝ :=
  let R := cornerPlane branch x
  let S := R - cornerHead x 2
  let u := cornerHead x 3
  let v := cornerHead x 4
  match i.val with
  | 0 => cornerHead x 0 - a
  | 1 => h - cornerHead x 0
  | 2 => cornerHead x 1 - h
  | 3 => d - cornerHead x 1
  | 4 => cornerPlane (!branch) x - R
  | 5 => R - 2 * a
  | 6 => cornerHead x 2 - (5 / 16) * R
  | 7 => a - cornerHead x 2
  | 8 => u - (50 / 227) * S
  | 9 => v - u
  | 10 => (10 / 29) * S - v
  | _ => v + 2 * u - S

private def cornerBranchRamp {r : ℕ} (width : ℝ) (branch : Bool) (x : Fin (5 + r) → ℝ) : ℝ :=
  (∏ i, smoothGateUpperStep width (cornerMargins branch x i)) *
  (∏ i : Fin r, smoothGateUpperStep width
    (cornerTail x i - (50 / 227) * (cornerPlane branch x - cornerHead x 2))) *
  ∏ i : Fin r, ∏ j : Fin r,
    if i < j then smoothGateUpperStep width (cornerTail x j - cornerTail x i) else 1

/-- The two branch ramps are combined as a union, with values in [0,1]
even where both ramps are positive. The product wall is imposed on the
physical product in `manuscriptWSeedCornerSmoothProfile`. -/
def manuscriptWSeedCornerLogRamp {r : ℕ} (width : ℝ) (x : Fin (5 + r) → ℝ) : ℝ :=
  (∏ i, smoothGateUpperStep width (x i - a / (227 / 50))) *
    (1 - (1 - cornerBranchRamp width false x) * (1 - cornerBranchRamp width true x))

private theorem prod_unitInterval {ι : Type*} [Fintype ι] (f : ι → ℝ)
    (hf : ∀ i, f i ∈ Set.Icc 0 1) : (∏ i, f i) ∈ Set.Icc 0 1 := by
  refine ⟨Finset.prod_nonneg (fun i _ => (hf i).1), ?_⟩
  calc
    _ ≤ ∏ _i : ι, (1 : ℝ) := Finset.prod_le_prod (fun i _ => (hf i).1) (fun i _ => (hf i).2)
    _ = _ := by simp

private theorem cornerBranchRamp_bounds {r : ℕ} (width : ℝ) (branch : Bool)
    (x : Fin (5 + r) → ℝ) : 0 ≤ cornerBranchRamp width branch x ∧ cornerBranchRamp width branch x ≤ 1 := by
  have horder (i j : Fin r) : (if i < j then smoothGateUpperStep width (cornerTail x j - cornerTail x i)
      else 1) ∈ Set.Icc (0 : ℝ) 1 := by
    split_ifs
    · exact smoothGateUpperStep_bounds _ _
    · exact ⟨zero_le_one, le_rfl⟩
  have h₁ := prod_unitInterval _ (fun i =>
    smoothGateUpperStep_bounds width (cornerMargins branch x i))
  have h₂ := prod_unitInterval _ (fun i : Fin r =>
    smoothGateUpperStep_bounds width
      (cornerTail x i - (50 / 227) * (cornerPlane branch x - cornerHead x 2)))
  have h₃ := prod_unitInterval _ (fun i : Fin r => prod_unitInterval _ (horder i))
  exact ⟨mul_nonneg (mul_nonneg h₁.1 h₂.1) h₃.1,
    mul_le_one₀ (mul_le_one₀ h₁.2 h₂.1 h₂.2) h₃.1 h₃.2⟩

theorem manuscriptWSeedCornerLogRamp_bounds {r : ℕ} (width : ℝ) (x : Fin (5 + r) → ℝ) :
    0 ≤ manuscriptWSeedCornerLogRamp width x ∧ manuscriptWSeedCornerLogRamp width x ≤ 1 := by
  have hb₀ := cornerBranchRamp_bounds width false x
  have hb₁ := cornerBranchRamp_bounds width true x
  have hU₀ := mul_nonneg (sub_nonneg.mpr hb₀.2) (sub_nonneg.mpr hb₁.2)
  have hU₁ := mul_le_one₀ (sub_le_self (1 : ℝ) hb₀.1) (sub_nonneg.mpr hb₁.2) (sub_le_self _ hb₁.1)
  have hbox := prod_unitInterval _ (fun i => smoothGateUpperStep_bounds width (x i - a / (227 / 50)))
  exact ⟨mul_nonneg hbox.1 (sub_nonneg.mpr hU₁), mul_le_one₀ hbox.2 (sub_nonneg.mpr hU₁) (sub_le_self _ hU₀)⟩

private theorem contDiff_cornerPlane {r : ℕ} (branch : Bool) :
    ContDiff ℝ ∞ (cornerPlane branch : (Fin (5 + r) → ℝ) → ℝ) := by
  cases branch
  · change ContDiff ℝ ∞ (fun x : Fin (5 + r) → ℝ => 1 / 2 - x (Fin.castAdd r (1 : Fin 5)) / 2 -
      x (Fin.castAdd r (0 : Fin 5)))
    fun_prop
  · change ContDiff ℝ ∞ (fun x : Fin (5 + r) → ℝ => 57 / 64 - 5 / 2 * x (Fin.castAdd r (1 : Fin 5)) -
      x (Fin.castAdd r (0 : Fin 5)))
    fun_prop

private theorem contDiff_cornerBranchRamp {r : ℕ} (width : ℝ) (branch : Bool) :
    ContDiff ℝ ∞ (cornerBranchRamp width branch : (Fin (5 + r) → ℝ) → ℝ) := by
  unfold cornerBranchRamp
  apply ContDiff.mul
  · apply ContDiff.mul
    · apply contDiff_prod
      intro i _
      apply (contDiff_smoothGateUpperStep width).comp
      fin_cases i <;> simp only [cornerMargins, cornerHead]
      all_goals
        have h₁ := contDiff_cornerPlane (r := r) branch
        have h₂ := contDiff_cornerPlane (r := r) (!branch)
        fun_prop (disch := assumption)
    · apply contDiff_prod
      intro i _
      apply (contDiff_smoothGateUpperStep width).comp
      have h₁ := contDiff_cornerPlane (r := r) branch
      dsimp only [cornerTail, cornerHead]
      fun_prop (disch := assumption)
  · apply contDiff_prod
    intro i _
    apply contDiff_prod
    intro j _
    by_cases hij : i < j
    · simp only [hij, if_true]
      apply (contDiff_smoothGateUpperStep width).comp
      dsimp only [cornerTail]
      fun_prop
    · simp only [hij, if_false]
      exact contDiff_const

theorem contDiff_manuscriptWSeedCornerLogRamp {r : ℕ} (width : ℝ) :
    ContDiff ℝ ∞ (manuscriptWSeedCornerLogRamp width : (Fin (5 + r) → ℝ) → ℝ) := by
  unfold manuscriptWSeedCornerLogRamp
  apply ContDiff.mul
  · apply contDiff_prod
    intro i _
    exact (contDiff_smoothGateUpperStep width).comp ((contDiff_apply _ _ i).sub contDiff_const)
  · exact contDiff_const.sub ((contDiff_const.sub (contDiff_cornerBranchRamp width false)).mul
      (contDiff_const.sub (contDiff_cornerBranchRamp width true)))

private theorem cornerHead_tail_ofFn {r : ℕ} {α : Type*} (w : Fin (5 + r) → α)
    {a₀ a₁ a₂ a₃ a₄ : α} {l : List α} (hw : List.ofFn w = [a₀, a₁, a₂, a₃, a₄] ++ l) :
    cornerHead w 0 = a₀ ∧ cornerHead w 1 = a₁ ∧ cornerHead w 2 = a₂ ∧
      cornerHead w 3 = a₃ ∧ cornerHead w 4 = a₄ ∧ List.ofFn (cornerTail w) = l := by
  rw [List.ofFn_add] at hw
  change List.ofFn (cornerHead w) ++ List.ofFn (cornerTail w) = _ at hw
  have hf : List.ofFn (cornerHead w) = [cornerHead w 0, cornerHead w 1, cornerHead w 2,
      cornerHead w 3, cornerHead w 4] := rfl
  simpa only [hf, List.cons_append, List.nil_append, List.cons.injEq] using hw

private theorem cornerBranchRamp_eq_one {r : ℕ} {width : ℝ} (hwidth : 0 < width)
    {x : Fin (5 + r) → ℝ} (branch : Bool)
    (hcap : cornerPlane branch x ≤ cornerPlane (!branch) x)
    (hg : manuscriptWSeedCornerLogGates ![cornerHead x 0, cornerHead x 1]
      (cornerHead x 2) (cornerHead x 3) (cornerHead x 4) (List.ofFn (cornerTail x)))
    (hs : Monotone (cornerTail x)) : cornerBranchRamp width branch x = 1 := by
  have hR : min (cornerPlane false x) (cornerPlane true x) = cornerPlane branch x := by
    cases branch
    · exact min_eq_left hcap
    · exact min_eq_right hcap
  unfold manuscriptWSeedCornerLogGates at hg
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hg
  have heq : min (1 / 2 - cornerHead x 1 / 2 - cornerHead x 0)
      (57 / 64 - 5 / 2 * cornerHead x 1 - cornerHead x 0) = cornerPlane branch x := hR
  rw [heq] at hg
  obtain ⟨hbox, hR₀, hq₀, hq₁, hu, huv, hv, hwall, htail, _⟩ := hg
  obtain ⟨hx₀, hx₁, hx₂, hx₃⟩ := mem_currentChenUpsilon6LogRectangle.mp hbox
  change a ≤ cornerHead x 0 at hx₀
  change cornerHead x 0 < h at hx₁
  change h ≤ cornerHead x 1 at hx₂
  change cornerHead x 1 < d at hx₃
  have hmargin (i : Fin 12) : 0 ≤ cornerMargins branch x i := by
    fin_cases i <;> simp only [cornerMargins] <;>
      linarith only [hcap, hR₀, hq₀, hq₁, hu, huv, hv, hwall, hx₀, hx₁, hx₂, hx₃]
  have h₁ : (∏ i, smoothGateUpperStep width (cornerMargins branch x i)) = 1 :=
    Finset.prod_eq_one (fun i _ => smoothGateUpperStep_eq_one hwidth (hmargin i))
  have h₂ : (∏ i : Fin r, smoothGateUpperStep width
      (cornerTail x i - (50 / 227) * (cornerPlane branch x - cornerHead x 2))) = 1 :=
    Finset.prod_eq_one (fun i _ => smoothGateUpperStep_eq_one hwidth
      (sub_nonneg.mpr (htail _ (List.mem_ofFn.mpr ⟨i, rfl⟩))))
  have h₃ : (∏ i : Fin r, ∏ j : Fin r,
      if i < j then smoothGateUpperStep width (cornerTail x j - cornerTail x i) else 1) = 1 := by
    apply Finset.prod_eq_one
    intro i _
    apply Finset.prod_eq_one
    intro j _
    split_ifs with hij
    · exact smoothGateUpperStep_eq_one hwidth (sub_nonneg.mpr (hs hij.le))
    · rfl
  simp only [cornerBranchRamp, h₁, h₂, h₃, one_mul]

theorem manuscriptWSeedCornerLogRamp_eq_one {N r : ℕ} (hN : 1 < N)
    {width : ℝ} (hwidth : 0 < width) {w : Fin (5 + r) → Fin (N + 1)}
    (hw : w ∈ manuscriptWSeedCornerGeometricCarrier N (5 + r)) :
    manuscriptWSeedCornerLogRamp width (fun i => physicalPrime N (w i).val) = 1 := by
  obtain ⟨hwT, t, q, p, l, hl, hs, _, hg⟩ := Finset.mem_filter.mp hw
  let x : Fin (5 + r) → ℝ := fun i => physicalPrime N (w i).val
  let wNat : Fin (5 + r) → ℕ := fun i => (w i).val
  obtain ⟨h₀, h₁, h₂, h₃, h₄, ht⟩ := cornerHead_tail_ofFn wNat hl
  have hcoord (i : Fin 5) : cornerHead x i = physicalPrime N (cornerHead wNat i) := rfl
  have ht' : List.ofFn (cornerTail x) = l.map (physicalPrime N) := by
    change List.ofFn (fun i => physicalPrime N (cornerTail wNat i)) = _
    rw [List.ofFn_comp' (cornerTail wNat) (physicalPrime N), ht]
  have hvec : (![physicalPrime N t.1, physicalPrime N t.2] : Fin 2 → ℝ) =
      currentChenUpsilon6LogCoordinates N t := by
    funext i
    fin_cases i <;> rfl
  have hg' : manuscriptWSeedCornerLogGates ![cornerHead x 0, cornerHead x 1]
      (cornerHead x 2) (cornerHead x 3) (cornerHead x 4) (List.ofFn (cornerTail x)) := by
    simpa only [hcoord, h₀, h₁, h₂, h₃, h₄, ht', hvec] using hg
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  have hsort : Monotone (cornerTail x) := by
    have hnat : Monotone (cornerTail wNat) := List.sortedLE_ofFn_iff.mp (ht.symm ▸ hs)
    intro i j hij
    have hp : 0 < cornerTail wNat i := ((Finset.mem_filter.mp hwT).2 (Fin.natAdd 5 i)).pos
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (Nat.cast_pos.mpr hp) (Nat.cast_le.mpr (hnat hij))) (Real.log_pos hNr).le
  have hf := (manuscriptWSeedCornerGeometricCarrier_support hN hw).2.1
  have hpow (i : Fin (5 + r)) : (N : ℝ) ^ x i = (w i).val :=
    actualPrimeTupleLog_rpow hN wNat (fun j => ((Finset.mem_filter.mp hwT).2 j).pos) i
  have hbox : (∏ i, smoothGateUpperStep width (x i - a / (227 / 50))) = 1 := by
    apply Finset.prod_eq_one
    intro i _
    apply smoothGateUpperStep_eq_one hwidth
    apply sub_nonneg.mpr
    apply (Real.rpow_le_rpow_left_iff hNr).mp
    rw [hpow]
    exact hf i
  unfold manuscriptWSeedCornerLogRamp
  change (_ : ℝ) * (1 - (1 - cornerBranchRamp width false x) *
    (1 - cornerBranchRamp width true x)) = 1
  rw [hbox, one_mul]
  rcases le_total (cornerPlane false x) (cornerPlane true x) with hle | hle
  · rw [cornerBranchRamp_eq_one hwidth false hle hg' hsort, sub_self, zero_mul, sub_zero]
  · rw [cornerBranchRamp_eq_one hwidth true hle hg' hsort, sub_self, mul_zero, sub_zero]

/-- Apply both product cutoffs to the complete original product. The
lower transition has endpoints Y and 2Y. The upper wall has a collar in
the product variable itself, rather than in log_N of the product. -/
def manuscriptWSeedCornerSmoothProfile {r : ℕ} (N : ℕ) (Y width collar : ℝ)
    (p : Fin (5 + r) → ℝ) : ℝ :=
  Real.smoothTransition ((∏ i, p i) / Y - 1) *
    smoothGateUpperStep collar (N - ∏ i, p i) *
    manuscriptWSeedCornerLogRamp width (fun i => Real.log (p i) / Real.log N)

theorem manuscriptWSeedCornerSmoothProfile_bounds {r : ℕ} (N : ℕ) (Y width collar : ℝ)
    (p : Fin (5 + r) → ℝ) :
    0 ≤ manuscriptWSeedCornerSmoothProfile N Y width collar p ∧
      manuscriptWSeedCornerSmoothProfile N Y width collar p ≤ 1 := by
  have h₀ := Real.smoothTransition.nonneg ((∏ i, p i) / Y - 1)
  have h₁ := smoothGateUpperStep_bounds collar (N - ∏ i, p i)
  have h₂ := manuscriptWSeedCornerLogRamp_bounds width (fun i => Real.log (p i) / Real.log N)
  exact ⟨mul_nonneg (mul_nonneg h₀ h₁.1) h₂.1,
    mul_le_one₀ (mul_le_one₀ (Real.smoothTransition.le_one _) h₁.1 h₁.2) h₂.1 h₂.2⟩

theorem contDiffOn_manuscriptWSeedCornerSmoothProfile {r : ℕ} (N : ℕ) (Y width collar : ℝ) :
    ContDiffOn ℝ ∞ (manuscriptWSeedCornerSmoothProfile (r := r) N Y width collar)
      {p | ∀ i, 0 < p i} := by
  have hP : ContDiff ℝ ∞ (fun p : Fin (5 + r) → ℝ => ∏ i, p i) :=
    contDiff_prod (fun i _ => contDiff_apply _ _ i)
  have hL : ContDiffOn ℝ ∞ (fun p : Fin (5 + r) → ℝ => fun i => Real.log (p i) / Real.log N)
      {p | ∀ i, 0 < p i} := by
    apply contDiffOn_pi.mpr
    intro i
    exact (Real.contDiffOn_log.comp (contDiff_apply ℝ ℝ i).contDiffOn
      (fun p hp => (hp i).ne')).div_const _
  exact ((Real.smoothTransition.contDiff.comp ((hP.div_const _).sub contDiff_const)).contDiffOn.mul
    ((contDiff_smoothGateUpperStep collar).comp (contDiff_const.sub hP)).contDiffOn).mul
      ((contDiff_manuscriptWSeedCornerLogRamp width).comp_contDiffOn hL)

theorem manuscriptWSeedCornerSmoothProfile_eq_one {N r : ℕ} (hN : 1 < N)
    {width Y collar : ℝ} (hwidth : 0 < width) (hY : 0 < Y) (hc : 0 < collar)
    {w : Fin (5 + r) → Fin (N + 1)}
    (hw : w ∈ manuscriptWSeedCornerGeometricCarrier N (5 + r))
    (hlo : 2 * Y ≤ (Part3.labelledProduct w : ℝ)) :
    manuscriptWSeedCornerSmoothProfile N Y width collar (fun i => (w i).val) = 1 := by
  have hprod : (∏ i, ((w i).val : ℝ)) = (Part3.labelledProduct w : ℝ) :=
    (Nat.cast_prod _ _).symm
  have hup : (Part3.labelledProduct w : ℝ) ≤ N := by
    exact_mod_cast (manuscriptWSeedCornerGeometricCarrier_support hN hw).1.le
  have hlow : Real.smoothTransition ((Part3.labelledProduct w : ℝ) / Y - 1) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith only [(le_div_iff₀ hY).mpr hlo])
  unfold manuscriptWSeedCornerSmoothProfile
  rw [hprod, hlow, smoothGateUpperStep_eq_one hc (sub_nonneg.mpr hup), one_mul, one_mul]
  exact manuscriptWSeedCornerLogRamp_eq_one hN hwidth hw

/-- Nonzero smooth values have uniform slot floors and a two-sided
complete-product window at the same target N. -/
theorem manuscriptWSeedCornerSmoothProfile_support {r N : ℕ} (hN : 1 < N)
    {width Y collar : ℝ} (hwidth : 0 < width) (hY : 0 < Y) (hc : 0 < collar)
    {p : Fin (5 + r) → ℝ} (hp : ∀ i, 0 < p i)
    (hw : manuscriptWSeedCornerSmoothProfile N Y width collar p ≠ 0) :
    (∀ i, (N : ℝ) ^ (a / (227 / 50) - width) < p i) ∧
      Y < ∏ i, p i ∧ (∏ i, p i) < (N : ℝ) + collar := by
  unfold manuscriptWSeedCornerSmoothProfile at hw
  have hl := left_ne_zero_of_mul (left_ne_zero_of_mul hw)
  have hu := right_ne_zero_of_mul (left_ne_zero_of_mul hw)
  have hg := right_ne_zero_of_mul hw
  unfold manuscriptWSeedCornerLogRamp at hg
  have hf := left_ne_zero_of_mul hg
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  have hlN := Real.log_pos hNr
  refine ⟨?_, ?_, ?_⟩
  · intro i
    have hgate := smoothGateUpperStep_nonzero_support hwidth
      (Finset.prod_ne_zero_iff.mp hf i (Finset.mem_univ i))
    have hlog : a / (227 / 50) - width < Real.log (p i) / Real.log N := by linarith only [hgate]
    apply (Real.log_lt_log_iff (Real.rpow_pos_of_pos (zero_lt_one.trans hNr) _) (hp i)).mp
    rw [Real.log_rpow (zero_lt_one.trans hNr)]
    exact (lt_div_iff₀ hlN).mp hlog
  · have h : 0 < (∏ i, p i) / Y - 1 := by
      exact lt_of_not_ge (fun h => hl (Real.smoothTransition.zero_of_nonpos h))
    simpa only [one_mul] using (lt_div_iff₀ hY).mp (show 1 < (∏ i, p i) / Y by linarith)
  · linarith only [smoothGateUpperStep_nonzero_support hc hu]

/-- The removed lower collar is paid on the actual positive count by
the number of complete products and the fixed-rank label multiplicity. -/
theorem manuscriptWSeedCorner_positive_sum_le_smooth {N r : ℕ} (hN : 1 < N)
    {width Y collar : ℝ} (hwidth : 0 < width) (hY : 0 < Y) (hc : 0 < collar)
    (F : ℕ → ℝ) (hF : ∀ m, 0 ≤ F m ∧ F m ≤ 1) :
    (∑ w ∈ Part3.labelledPrimeTuples (5 + r) N,
        manuscriptWSeedCornerRankWeight N (fun _ => False) (5 + r) w * F (Part3.labelledProduct w)) ≤
      (∑ w ∈ Part3.labelledPrimeTuples (5 + r) N,
        manuscriptWSeedCornerSmoothProfile N Y width collar (fun i => (w i).val) * F (Part3.labelledProduct w)) +
        ((5 + r) ^ (5 + r) : ℕ) * (2 * Y) := by
  let k := 5 + r
  let T := Part3.labelledPrimeTuples k N
  let G := manuscriptWSeedCornerGeometricCarrier N k
  let L := G.filter fun w => (Part3.labelledProduct w : ℝ) < 2 * Y
  let W := manuscriptWSeedCornerRankWeight N (fun _ => False) k
  let V : (Fin (5 + r) → Fin (N + 1)) → ℝ :=
    fun w => manuscriptWSeedCornerSmoothProfile N Y width collar (fun i => (w i).val)
  have hL : L ⊆ T := fun _ hw => (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).1
  have hmaps (w) (hw : w ∈ L) : Part3.labelledProduct w ∈ Finset.Icc 1 ⌊2 * Y⌋₊ := by
    have hprime := (Finset.mem_filter.mp (hL hw)).2
    exact Finset.mem_Icc.mpr ⟨Finset.prod_pos (fun i _ => (hprime i).pos),
      (Nat.le_floor_iff (by positivity : 0 ≤ 2 * Y)).mpr (Finset.mem_filter.mp hw).2.le⟩
  have hCount : L.card ≤ ⌊2 * Y⌋₊ * k ^ k := by
    calc
      _ = ∑ m ∈ Finset.Icc 1 ⌊2 * Y⌋₊, (L.filter (fun w => Part3.labelledProduct w = m)).card :=
        Finset.card_eq_sum_card_fiberwise hmaps
      _ ≤ ∑ _m ∈ Finset.Icc 1 ⌊2 * Y⌋₊, k ^ k :=
        Finset.sum_le_sum (fun m _ => p5z_marked_prime_product_fibre_card_le L hL m)
      _ = _ := by simp
  have hPaid : (L.card : ℝ) ≤ ((k ^ k : ℕ) : ℝ) * (2 * Y) := by
    calc
      _ ≤ ((⌊2 * Y⌋₊ : ℕ) : ℝ) * (k ^ k : ℕ) := by exact_mod_cast hCount
      _ ≤ (2 * Y) * (k ^ k : ℕ) :=
        mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (Nat.cast_nonneg _)
      _ = _ := mul_comm _ _
  calc
    _ ≤ ∑ w ∈ T, (V w * F (Part3.labelledProduct w) + if w ∈ L then 1 else 0) := by
      apply Finset.sum_le_sum
      intro w hw
      change W w * F (Part3.labelledProduct w) ≤
        V w * F (Part3.labelledProduct w) + if w ∈ L then 1 else 0
      have hV := (manuscriptWSeedCornerSmoothProfile_bounds N Y width collar
        (fun i => (w i).val)).1
      have hf := hF (Part3.labelledProduct w)
      by_cases hz : W w = 0
      · rw [hz, zero_mul]
        exact add_nonneg (mul_nonneg hV hf.1) (by split_ifs <;> norm_num)
      · have hG : w ∈ G := manuscriptWSeedCornerRankSupport_subset_geometric hN
          (Finset.mem_filter.mpr ⟨hw, hz⟩)
        have hone : W w = 1 := (manuscriptWSeed_corner_rank_support hN hz).1
        rw [hone, one_mul]
        by_cases hlo : 2 * Y ≤ (Part3.labelledProduct w : ℝ)
        · have hVe : V w = 1 := manuscriptWSeedCornerSmoothProfile_eq_one hN hwidth hY hc hG hlo
          rw [hVe, one_mul]
          exact le_add_of_nonneg_right (by split_ifs <;> norm_num)
        · have hmem : w ∈ L := Finset.mem_filter.mpr ⟨hG, lt_of_not_ge hlo⟩
          rw [if_pos hmem]
          exact hf.2.trans (le_add_of_nonneg_left (mul_nonneg hV hf.1))
    _ = (∑ w ∈ T, V w * F (Part3.labelledProduct w)) + L.card := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter]
      rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hL]
      simp
    _ ≤ _ := add_le_add le_rfl hPaid

open P2EnhancedTwentyOneTrimError (cleanCount) in
/-- The actual unpaired corner count is dominated by the smooth positive
count at the original trim scale. One error budget pays all ranks. -/
theorem eventually_manuscriptWSeedCorner_count_le_smooth (kappa width epsilon : ℝ)
    (hkappa : 0 < kappa) (hwidth : 0 < width) (heps : 0 < epsilon) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ collar : ℝ, 0 < collar →
      (∑ t ∈ manuscriptRows N (fun _ => False), ∑ q ∈ manuscriptWSeedPrimes N t,
        ∑ p ∈ manuscriptWSeedCornerPairs N t q,
          let b := t.1 * t.2 * q
          cleanCount N b (b * p.1 * p.2)
            (P2EnhancedTwentyOneSameQWeighted.cutoff (manuscriptPrimeLevel N t) b (227 / 50))) ≤
      (∑ r ∈ Finset.range (⌊(a / (227 / 50))⁻¹⌋₊ + 1 - 5),
        ∑ w ∈ Part3.labelledPrimeTuples (5 + r) N,
          manuscriptWSeedCornerSmoothProfile N ((N : ℝ) ^ (1 - kappa)) width collar
            (fun i => (w i).val) * (if (N - Part3.labelledProduct w).Prime then (1 : ℝ) else 0)) +
        epsilon * singularNormalization N := by
  let H := ⌊(a / (227 / 50))⁻¹⌋₊ + 1
  let R := Finset.range (H - 5)
  let C : ℝ := 2 * ∑ r ∈ R, (((5 + r) ^ (5 + r) : ℕ) : ℝ)
  have hpay := eventually_powerLog_le_singularNormalization C (1 - kappa) 0
    (by linarith only [hkappa]) epsilon heps
  filter_upwards [hpay, eventually_ge_atTop (4 : ℕ)] with N hcost hN
  intro he collar hc
  let Y := (N : ℝ) ^ (1 - kappa)
  let F (m : ℕ) := if (N - m).Prime then (1 : ℝ) else 0
  have hF (m) : 0 ≤ F m ∧ F m ≤ 1 := by unfold F; split_ifs <;> norm_num
  have hY : 0 < Y := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _
  have hN1 : 1 < N := by omega
  let f (k : ℕ) := ∑ w ∈ Part3.labelledPrimeTuples k N,
      manuscriptWSeedCornerRankWeight N (fun _ => False) k w * F (Part3.labelledProduct w)
  have hf (k : ℕ) (hk : ¬ 5 ≤ k) : f k = 0 := by
    apply Finset.sum_eq_zero
    intro w hw
    rw [manuscriptWSeedCornerRankWeight_eq_log_gates hN1 hw]
    split_ifs with hg
    · obtain ⟨t, q, p, l, hl, _, _, _, _⟩ := hg
      have hlen := congrArg List.length hl
      simp only [List.length_ofFn, List.length_append, List.length_cons, List.length_nil] at hlen
      omega
    · exact zero_mul _
  rw [manuscriptWSeed_corner_positive_count_eq hN he]
  change (∑ k ∈ Finset.range H, f k) ≤ _
  have hsum : (∑ k ∈ Finset.range H, f k) = ∑ r ∈ R, f (5 + r) := by
    have hi : ((Finset.range H).filter (fun k => 5 ≤ k)) = Finset.Ico 5 H := by
      ext k
      simp [and_comm]
    calc
      _ = ∑ k ∈ (Finset.range H).filter (fun k => 5 ≤ k), f k := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro k _
        by_cases hk : 5 ≤ k
        · simp [hk]
        · simp [hk, hf k hk]
      _ = _ := by
        rw [hi, Finset.sum_Ico_eq_sum_range]
  rw [hsum]
  let g (r : ℕ) := ∑ w ∈ Part3.labelledPrimeTuples (5 + r) N,
    manuscriptWSeedCornerSmoothProfile N Y width collar (fun i => (w i).val) * F (Part3.labelledProduct w)
  calc
    _ ≤ ∑ r ∈ R, (g r + ((5 + r) ^ (5 + r) : ℕ) * (2 * Y)) := by
      apply Finset.sum_le_sum
      intro r _
      exact manuscriptWSeedCorner_positive_sum_le_smooth hN1 hwidth hY hc F hF
    _ = (∑ r ∈ R, g r) + C * Y := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      dsimp only [C]
      ring
    _ ≤ _ := add_le_add le_rfl (by simpa only [pow_zero, mul_one, Y] using hcost)

def manuscriptWSeedCornerDyadicCutoff (x : ℝ) : ℝ := Real.smoothTransition (2 - x)

private theorem cornerDyadicCutoff_lo : ∀ x ≤ 1, manuscriptWSeedCornerDyadicCutoff x = 1 := by
  intro x hx
  exact Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 - x)

private theorem cornerDyadicCutoff_hi : ∀ x ≥ 2, manuscriptWSeedCornerDyadicCutoff x = 0 := by
  intro x hx
  exact Real.smoothTransition.zero_of_nonpos (by linarith : 2 - x ≤ 0)

/-- Insert the original nonnegative dyadic partition into the actual
smoothed source, using the same physical rho and coprime mean. -/
theorem manuscriptWSeedCornerSmoothPP_eq_charts (N r : ℕ) (Y width collar : ℝ)
    (Q : Finset ℕ) (rho : ℕ → ℝ) :
    let H := Nat.log 2 N + 2
    let V (w : Fin (5 + r) → Fin (N + 1)) :=
      manuscriptWSeedCornerSmoothProfile N Y width collar (fun i => (w i).val)
    Part3.primeProductSignedError (5 + r) N N Q rho V =
      ∑ j ∈ Fintype.piFinset (fun _ : Fin (5 + r) => Finset.range H),
        Part3.primeProductSignedError (5 + r) N N Q rho
          (fun w => V w * Part3.originalDyadicChartWeight manuscriptWSeedCornerDyadicCutoff 0 j w) := by
  apply Part3.primeProductSignedError_eq_sum_originalDyadicCharts
  · exact cornerDyadicCutoff_lo
  · exact cornerDyadicCutoff_hi
  · intro w hw _ i
    have hp := (Finset.mem_filter.mp hw).2 i
    have hi : (1 : ℝ) ≤ (w i).val := by exact_mod_cast hp.one_le
    norm_num
    linarith
  · intro w _ _ i
    have he : (0 : ℤ) - 1 + ((Nat.log 2 N + 2 : ℕ) : ℤ) = ((Nat.log 2 N + 1 : ℕ) : ℤ) := by omega
    rw [he, zpow_natCast, div_le_one (by positivity)]
    exact_mod_cast (Nat.le_of_lt_succ (w i).isLt).trans
      (Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) N).le

/-- A nonzero original dyadic chart controls the scale of the complete
product, with a factor of two per labelled slot. -/
theorem manuscriptWSeedCornerSmoothChart_scale {N r : ℕ} (hN : 1 < N)
    {width Y collar : ℝ} (hwidth : 0 < width) (hY : 0 < Y) (hc : 0 < collar)
    (j : Fin (5 + r) → ℕ) {w : Fin (5 + r) → Fin (N + 1)}
    (hw : w ∈ Part3.labelledPrimeTuples (5 + r) N)
    (hn : manuscriptWSeedCornerSmoothProfile N Y width collar (fun i => (w i).val) *
        Part3.originalDyadicChartWeight manuscriptWSeedCornerDyadicCutoff 0 j w ≠ 0) :
    let X := ∏ i, (2 : ℝ) ^ j i
    Y / (2 : ℝ) ^ (5 + r) < X ∧ X < (2 : ℝ) ^ (5 + r) * ((N : ℝ) + collar) := by
  let f (i : Fin (5 + r)) : ℝ := (w i).val
  let scale (i : Fin (5 + r)) : ℝ := (2 : ℝ) ^ j i
  have hp (i) : 0 < f i := Nat.cast_pos.mpr ((Finset.mem_filter.mp hw).2 i).pos
  obtain ⟨_, hlo, hhi⟩ := manuscriptWSeedCornerSmoothProfile_support hN hwidth hY hc hp
    (left_ne_zero_of_mul hn)
  have hchart := right_ne_zero_of_mul hn
  unfold Part3.originalDyadicChartWeight at hchart
  have hwind (i : Fin (5 + r)) : 1 / 2 < f i / scale i ∧ f i / scale i < 2 := by
    have h := Part3.originalDyadicWindow_support manuscriptWSeedCornerDyadicCutoff (0 + (j i : ℤ)) (f i)
      cornerDyadicCutoff_lo cornerDyadicCutoff_hi
      (Finset.prod_ne_zero_iff.mp hchart i (Finset.mem_univ i))
    simpa only [zero_add, zpow_natCast, scale] using h
  have hscale (i : Fin (5 + r)) : 0 < scale i := by dsimp only [scale]; positivity
  constructor
  · apply (div_lt_iff₀ (by positivity)).mpr
    calc
      Y < ∏ i, f i := hlo
      _ ≤ ∏ i, (2 : ℝ) * scale i :=
        Finset.prod_le_prod (fun i _ => (hp i).le)
          (fun i _ => ((div_lt_iff₀ (hscale i)).mp (hwind i).2).le)
      _ = _ := by simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, scale]; exact mul_comm _ _
  · calc
      (∏ i, scale i) ≤ ∏ i, (2 : ℝ) * f i :=
        Finset.prod_le_prod (fun i _ => (hscale i).le) (fun i _ => by
          have h := (lt_div_iff₀ (hscale i)).mp (hwind i).1
          linarith only [h])
      _ = (2 : ℝ) ^ (5 + r) * ∏ i, f i := by
        simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ < _ := mul_lt_mul_of_pos_left hhi (by positivity)

end

end ImbalancedChen.P5U6CausalLevelGeometry
