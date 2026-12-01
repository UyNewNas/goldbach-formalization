import ImbalancedChen.P3BSharpTwoLongMellin
import ImbalancedChen.P3BSharpBrunMean
import ImbalancedChen.Part3TwoLongRoughSigned
import ImbalancedChen.TotientReciprocalBudget
import ImbalancedChen.P3BActualAttachedCoarseCap

/-! Sharp two-long (E3)/(E4) on the literal retained-mode intervals.
All three terms are paid: the weighted upper discrepancy, the positive
gap discrepancy, and its exact primitive mean. No independent
smooth-majorant supplier is needed for this right-closed rectangle. -/

namespace ImbalancedChen.P3BSharpTwoLongRough
noncomputable section
open Classical Finset Part3 P3BSharpTwoLongBrun P3BSharpTwoLongMellin P3BSharpBrunMean
open scoped BigOperators

theorem norm_twoLongJointError_Ioc_rough_le
    (q a L H M V z h : ℕ) (A P : Finset ℕ) (alpha f g : ℕ → ℂ)
    (hq : 0 < q) (ha : a.Coprime q) (hz : 1 ≤ z)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≤ z) (hh : Even h)
    (hf : ∀ n ∈ Ioc L H, ‖f n‖ ≤ 1)
    (hg : ∀ v ∈ Ioc M V, ‖g v‖ ≤ 1)
    {E : ℝ} (hE : (∑ p ∈ P, (p : ℝ)⁻¹) ^ (h+1) / (h+1).factorial ≤ E) :
    ‖twoLongJointError q a A (Ioc L H) (Ioc M V)
      (fun m n v => alpha m * f n * g v *
        ((brunRoughIndicator P n * brunRoughIndicator P v : ℤ) : ℂ))‖ ≤
      (∑ m ∈ A, ‖alpha m‖) *
      (intervalVariation L H f * intervalVariation M V g * ((z : ℝ)^h)^2 *
        sharpCompletionCost q + 2 * (((z : ℝ)^(h+1))^2 * sharpCompletionCost q) +
        4 * (H : ℝ) * (V : ℝ) * E * (1+E) / (q.totient : ℝ)) := by
  let Up (n v : ℕ) : ℂ := f n * g v * ((brunProjector P h n * brunProjector P h v : ℤ) : ℂ)
  let Gap (n v : ℕ) : ℂ := (twoLongBrunGap P h n v : ℂ)
  let J := ∑ m ∈ A, ‖alpha m‖
  let U := intervalVariation L H f * intervalVariation M V g * (((z : ℝ)^h)^2 * sharpCompletionCost q)
  let G := 2 * (((z : ℝ)^(h+1))^2 * sharpCompletionCost q)
  have hUpper :
      ‖twoLongJointError q a A (Ioc L H) (Ioc M V)
        (fun m n v => alpha m * Up n v)‖ ≤ J * U := by
    rw [twoLongJointError_factor_short, mul_comm J U, mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun m hm => ?_)
    rw [norm_mul, mul_comm U]
    exact mul_le_mul_of_nonneg_left
      (norm_twoLongProductError_Ioc_brunUpper_weighted_le
        q a m L H M V z h P f g hq ha hz hP) (norm_nonneg _)
  have hGap :
      ‖twoLongJointError q a A (Ioc L H) (Ioc M V)
        (fun m n v => (‖alpha m‖ : ℂ) * Gap n v)‖ ≤ J * G := by
    rw [twoLongJointError_factor_short, mul_comm J G, mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun m hm => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), mul_comm G]
    exact mul_le_mul_of_nonneg_left
      (norm_twoLongProductError_Ioc_brunGap_le q a m L H M V z h P hq ha hz hP hh)
      (norm_nonneg _)
  have hCompare := twoLongJointError_sub_norm_le_brun q a A (Ioc L H) (Ioc M V) P h
    alpha f g (fun _ => 1) (fun _ => 1) (fun p hp => (hP p hp).1) hh hf hg
  simp only [mul_one, Complex.ofReal_mul] at hCompare
  have hUpEq :
      (fun m n v => alpha m * f n * g v *
        ((brunProjector P h n * brunProjector P h v : ℤ) : ℂ)) =
        fun m n v => alpha m * Up n v := by
    funext m n v
    dsimp only [Up]
    ring
  rw [hUpEq] at hCompare
  have hMean := twoLongJointMean_brunGap_Ioc_le q L H M V h A P alpha
    (fun p hp => (hP p hp).1) hh hE
  change ‖twoLongJointError q a A (Ioc L H) (Ioc M V)
      (fun m n v => alpha m * f n * g v *
        ((brunRoughIndicator P n * brunRoughIndicator P v : ℤ) : ℂ)) -
      twoLongJointError q a A (Ioc L H) (Ioc M V) (fun m n v => alpha m * Up n v)‖ ≤
        ‖twoLongJointError q a A (Ioc L H) (Ioc M V) (fun m n v => (‖alpha m‖ : ℂ) * Gap n v)‖ +
        2 * twoLongJointMean q A (Ioc L H) (Ioc M V)
          (fun m n v => ‖alpha m‖ * twoLongBrunGap P h n v) at hCompare
  let R := twoLongJointError q a A (Ioc L H) (Ioc M V)
      (fun m n v => alpha m * f n * g v *
        ((brunRoughIndicator P n * brunRoughIndicator P v : ℤ) : ℂ))
  let B := twoLongJointError q a A (Ioc L H) (Ioc M V) (fun m n v => alpha m * Up n v)
  change ‖R‖ ≤ _
  calc
    _ = ‖(R-B)+B‖ := by rw [sub_add_cancel]
    _ ≤ ‖R-B‖ + ‖B‖ := norm_add_le _ _
    _ ≤ (J*G + 2 * (J * (2 * (H : ℝ) * (V : ℝ) * E * (1+E)) / (q.totient : ℝ))) + J*U :=
      add_le_add (hCompare.trans (add_le_add hGap (mul_le_mul_of_nonneg_left hMean (by norm_num)))) hUpper
    _ = _ := by dsimp only [J, G, U]; ring


open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

/-- The completion cost summed over the original positive modulus cap.
Only a second divisor moment is needed, since the active coefficient
has norm at most one. -/
theorem sum_weighted_sharpCompletionCost_le
    (Q : Finset ℕ) (R : ℕ) (rho : ℕ → ℂ)
    (hR : 1 ≤ R) (hQ : Q ⊆ Ioc 0 R)
    (hrho : ∀ q ∈ Q, ‖rho q‖ ≤ 1) :
    (∑ q ∈ Q, ‖rho q‖ * sharpCompletionCost q) ≤
      8 * (R : ℝ) * Real.sqrt R * (1 + Real.log R)^5 := by
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hsR : 1 ≤ Real.sqrt (R : ℝ) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hR'
  have hlR : 0 ≤ Real.log (R : ℝ) := Real.log_nonneg hR'
  have hpoint (q : ℕ) (hq : q ∈ Q) :
      ‖rho q‖ * sharpCompletionCost q ≤
        (8 * Real.sqrt R * (1 + Real.log R)^2) *
          (q.divisors.card : ℝ)^2 := by
    obtain ⟨hq0, hqR⟩ := mem_Ioc.mp (hQ hq)
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (Nat.succ_le_of_lt hq0)
    have hqR' : (q : ℝ) ≤ R := by exact_mod_cast hqR
    have hφ : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq0
    have hlog : (1 + Real.log (q : ℝ))^2 ≤ (1 + Real.log (R : ℝ))^2 :=
      pow_le_pow_left₀ (by linarith [Real.log_nonneg hq1])
        (add_le_add_right (Real.log_le_log (zero_lt_one.trans_le hq1) hqR') 1) 2
    have hs : Real.sqrt (q : ℝ) + 1 / (q.totient : ℝ) ≤ 2 * Real.sqrt R := by
      have hs1 := Real.sqrt_le_sqrt hqR'
      have hs2 := div_le_self (show (0 : ℝ) ≤ 1 by norm_num) hφ
      linarith
    have hC : 0 ≤ sharpCompletionCost q := by unfold sharpCompletionCost; positivity
    calc
      _ ≤ 1 * sharpCompletionCost q := mul_le_mul_of_nonneg_right (hrho q hq) hC
      _ = sharpCompletionCost q := one_mul _
      _ ≤ 4 * (q.divisors.card : ℝ)^2 * (1 + Real.log R)^2 * (2 * Real.sqrt R) := by
        unfold sharpCompletionCost
        exact mul_le_mul (mul_le_mul_of_nonneg_left hlog (by positivity)) hs
          (by positivity) (by positivity)
      _ = _ := by ring
  have hsum :
      (∑ q ∈ Q, (q.divisors.card : ℝ)^2) ≤
        (R : ℝ) * (1 + Real.log R)^3 := by
    refine (sum_le_sum_of_subset_of_nonneg hQ (fun _ _ _ => by positivity)).trans ?_
    simpa only [Nat.floor_natCast, fouvryTau_two, show 2^2-1 = (3:ℕ) by decide] using
      (sum_fouvryTau_pow_le_real (k := 2) (by norm_num) 2 hR')
  calc
    _ ≤ ∑ q ∈ Q, (8 * Real.sqrt R * (1+Real.log R)^2) * (q.divisors.card : ℝ)^2 :=
      sum_le_sum hpoint
    _ ≤ (8 * Real.sqrt R * (1+Real.log R)^2) * ((R : ℝ) * (1+Real.log R)^3) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

/-- Sum over the literal modulus weights (no replacement by a new
coefficient). The completion term and the primitive mean term use
the actual cap, and the actual reciprocal-totient budget. -/
theorem norm_twoLongJointSignedError_Ioc_rough_le
    (a R L H M V z h : ℕ) (Q A P : Finset ℕ) (rho alpha f g : ℕ → ℂ)
    (hR : 1 ≤ R) (hQ : Q ⊆ Ioc 0 R)
    (ha : ∀ q ∈ Q, a.Coprime q) (hrho : ∀ q ∈ Q, ‖rho q‖ ≤ 1)
    (hz : 1 ≤ z) (hP : ∀ p ∈ P, p.Prime ∧ p ≤ z) (hh : Even h)
    (hf : ∀ n ∈ Ioc L H, ‖f n‖ ≤ 1)
    (hg : ∀ v ∈ Ioc M V, ‖g v‖ ≤ 1)
    {E : ℝ} (hE : (∑ p ∈ P, (p : ℝ)⁻¹) ^ (h+1) / (h+1).factorial ≤ E) :
    ‖twoLongJointSignedError Q A (Ioc L H) (Ioc M V) a rho
      (fun m n v => alpha m * f n * g v *
        ((brunRoughIndicator P n * brunRoughIndicator P v : ℤ) : ℂ))‖ ≤
      (∑ m ∈ A, ‖alpha m‖) *
      ((intervalVariation L H f * intervalVariation M V g * ((z : ℝ)^h)^2 +
        2 * ((z : ℝ)^(h+1))^2) *
        (8 * (R : ℝ) * Real.sqrt R * (1+Real.log R)^5) +
        16 * (H : ℝ) * (V : ℝ) * E * (1+E) * (1+Real.log R)) := by
  let J := ∑ m ∈ A, ‖alpha m‖
  let F := intervalVariation L H f * intervalVariation M V g * ((z : ℝ)^h)^2 +
      2 * ((z : ℝ)^(h+1))^2
  let G := 4 * (H : ℝ) * (V : ℝ) * E * (1+E)
  have hE0 : 0 ≤ E := (by positivity : 0 ≤ (∑ p ∈ P, (p : ℝ)⁻¹) ^ (h+1) / (h+1).factorial).trans hE
  have hJ : 0 ≤ J := sum_nonneg fun _ _ => norm_nonneg _
  have hF : 0 ≤ F := by
    dsimp only [F]
    have hvar₀ := intervalVariation_nonneg L H f
    have hvar₁ := intervalVariation_nonneg M V g
    positivity
  have hG : 0 ≤ G := by dsimp only [G]; positivity
  have hpoint (q : ℕ) (hq : q ∈ Q) :
      ‖twoLongJointError q a A (Ioc L H) (Ioc M V)
        (fun m n v => alpha m * f n * g v *
          ((brunRoughIndicator P n * brunRoughIndicator P v : ℤ) : ℂ))‖ ≤
        J * (F * sharpCompletionCost q + G / (q.totient : ℝ)) := by
    have hb := norm_twoLongJointError_Ioc_rough_le q a L H M V z h A P alpha f g
      (mem_Ioc.mp (hQ hq)).1 (ha q hq) hz hP hh hf hg hE
    refine hb.trans_eq ?_
    dsimp only [F, G, J]
    ring
  have hφ :
      (∑ q ∈ Q, ‖rho q‖ / (q.totient : ℝ)) ≤ 4 * (1+Real.log R) := by
    calc
      _ ≤ ∑ q ∈ Q, (1 : ℝ) / (q.totient : ℝ) :=
        sum_le_sum fun q hq => div_le_div_of_nonneg_right (hrho q hq) (Nat.cast_nonneg _)
      _ ≤ _ := by
        have hs : Q ⊆ Icc 1 R := fun q hq =>
          mem_Icc.mpr ⟨Nat.succ_le_of_lt (mem_Ioc.mp (hQ hq)).1, (mem_Ioc.mp (hQ hq)).2⟩
        have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
        simpa only [max_eq_right hR'] using sum_reciprocal_totient_subset_le_log Q R hs
  unfold twoLongJointSignedError
  calc
    _ ≤ ∑ q ∈ Q, ‖rho q‖ * (J * (F * sharpCompletionCost q + G / (q.totient : ℝ))) := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun q hq => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hpoint q hq) (norm_nonneg _)
    _ = J * (F * (∑ q ∈ Q, ‖rho q‖ * sharpCompletionCost q) +
      G * ∑ q ∈ Q, ‖rho q‖ / (q.totient : ℝ)) := by
      simp only [mul_add, sum_add_distrib, mul_sum]
      apply congrArg₂ HAdd.hAdd <;> apply sum_congr rfl <;> intro q _ <;> ring
    _ ≤ J * (F * (8 * (R : ℝ) * Real.sqrt R * (1+Real.log R)^5) +
      G * (4 * (1+Real.log R))) := by
      exact mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left (sum_weighted_sharpCompletionCost_le Q R rho hR hQ hrho) hF)
        (mul_le_mul_of_nonneg_left hφ hG)) hJ
    _ = _ := by dsimp only [J, F, G]; ring



open P3BActualAttachedCoarseCap

/-- Apply the right-closed rough two-long estimate to the actual compact
upper policy, retaining its full attached Q and rho. Only zero weights
are removed in the proof. No modulus or coefficient is re-selected. -/
theorem norm_actual_attached_twoLongJointSignedError_Ioc_rough_le
    (e hPolicy epsilon : ℝ) (mesh N : ℕ) (cap : ℕ → ℕ)
    (L H M V z h : ℕ) (A P : Finset ℕ) (alpha f g : ℕ → ℂ)
    (hN : 2 ≤ N) (he₀ : 0 ≤ e) (he : e ≤ 1/384) (hepsilon : epsilon ≤ e)
    (hz : 1 ≤ z) (hP : ∀ p ∈ P, p.Prime ∧ p ≤ z) (hh : Even h)
    (hf : ∀ n ∈ Ioc L H, ‖f n‖ ≤ 1)
    (hg : ∀ v ∈ Ioc M V, ‖g v‖ ≤ 1)
    {E : ℝ} (hE : (∑ p ∈ P, (p : ℝ)⁻¹) ^ (h+1) / (h+1).factorial ≤ E) :
    let retain := fun M => actualExtendedThirdCompactUpperPolicy e hPolicy mesh M false
    let Q := attachedUpperModuli 1 thirdPrefixRho epsilon retain cap N
    let rho := fun q => (attachedUpperCoefficient 1 thirdPrefixRho epsilon retain cap N q : ℂ)
    let R := Nat.floor ((N : ℝ)^thirdPrefixTheta)
    ‖twoLongJointSignedError Q A (Ioc L H) (Ioc M V) N rho
      (fun m n v => alpha m * f n * g v *
        ((brunRoughIndicator P n * brunRoughIndicator P v : ℤ) : ℂ))‖ ≤
      (∑ m ∈ A, ‖alpha m‖) *
      ((intervalVariation L H f * intervalVariation M V g * ((z : ℝ)^h)^2 +
        2 * ((z : ℝ)^(h+1))^2) *
        (8 * (R : ℝ) * Real.sqrt R * (1+Real.log R)^5) +
        16 * (H : ℝ) * (V : ℝ) * E * (1+E) * (1+Real.log R)) := by
  intro retain Q rho R
  let Q' := activeModuli e hPolicy epsilon mesh N cap
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hR : 1 ≤ R := by
    change 1 ≤ Nat.floor ((N : ℝ)^thirdPrefixTheta)
    apply Nat.le_floor
    simpa only [Nat.cast_one] using Real.one_le_rpow hN1 (by norm_num [thirdPrefixTheta])
  have hQ' : Q' ⊆ Ioc 0 R := by
    intro q hq
    obtain ⟨hqpos, _, _, _, hqcap⟩ :=
      activeModuli_geometry e hPolicy epsilon mesh N cap hN he₀ he hepsilon hq
    exact mem_Ioc.mpr ⟨hqpos, Nat.le_floor hqcap⟩
  have ha : ∀ q ∈ Q', N.Coprime q := by
    intro q hq
    exact (activeModuli_geometry e hPolicy epsilon mesh N cap hN he₀ he hepsilon hq).2.2.1.symm
  have hrho : ∀ q ∈ Q', ‖rho q‖ ≤ 1 := by
    intro q hq
    exact (activeModuli_geometry e hPolicy epsilon mesh N cap hN he₀ he hepsilon hq).2.2.2.1
  let w (m n v : ℕ) : ℂ := alpha m * f n * g v *
    ((brunRoughIndicator P n * brunRoughIndicator P v : ℤ) : ℂ)
  have heq : twoLongJointSignedError Q A (Ioc L H) (Ioc M V) N rho w =
      twoLongJointSignedError Q' A (Ioc L H) (Ioc M V) N rho w := by
    unfold twoLongJointSignedError
    symm
    apply sum_subset (show Q' ⊆ Q from filter_subset _ _)
    intro q hq hnot
    have hzq : attachedUpperCoefficient 1 thirdPrefixRho epsilon retain cap N q = 0 := by
      by_contra hne
      exact hnot (mem_filter.mpr ⟨hq, hne⟩)
    change (attachedUpperCoefficient 1 thirdPrefixRho epsilon retain cap N q : ℂ) * _ = 0
    rw [hzq, Complex.ofReal_zero, zero_mul]
  change ‖twoLongJointSignedError Q A (Ioc L H) (Ioc M V) N rho w‖ ≤ _
  rw [heq]
  exact norm_twoLongJointSignedError_Ioc_rough_le N R L H M V z h Q' A P
    rho alpha f g hR hQ' ha hrho hz hP hh hf hg hE

end
end ImbalancedChen.P3BSharpTwoLongRough

#print axioms ImbalancedChen.P3BSharpTwoLongRough.norm_twoLongJointError_Ioc_rough_le


#print axioms ImbalancedChen.P3BSharpTwoLongRough.sum_weighted_sharpCompletionCost_le
#print axioms ImbalancedChen.P3BSharpTwoLongRough.norm_twoLongJointSignedError_Ioc_rough_le

#print axioms ImbalancedChen.P3BSharpTwoLongRough.norm_actual_attached_twoLongJointSignedError_Ioc_rough_le
