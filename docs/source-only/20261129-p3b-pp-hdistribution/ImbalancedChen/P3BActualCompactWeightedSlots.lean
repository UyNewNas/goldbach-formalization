import ImbalancedChen.P3BActualCompactWordFourier
import ImbalancedChen.P3BActualCompactWWordMedium
import ImbalancedChen.P3BMarkedMediumSquarefreeReturn

/-! The compact Fourier modes retain their original slot indices when
the fixed endpoint partition permutes the interval labels. -/
namespace ImbalancedChen.P5Z.ActualCompactWeightedSlots

noncomputable section
open Classical Filter Finset
open scoped BigOperators
open Part3 Part3.MarkedWholeBoxTensor
open Part3.ActualWFineWordAdapter Part3.ActualWThreeCapacityRun
open private norm_fibre_le from ImbalancedChen.P3BMarkedMediumSquarefreeReturn
open private box_cons from ImbalancedChen.P3BActualCompactSelectedWordMedium

private theorem lift_perm {α β : Type*} (f : α → β) {a b : List β} (h : a.Perm b) :
    ∀ l : List α, l.map f = a → ∃ r, l.Perm r ∧ r.map f = b := by
  induction h with
  | nil =>
    intro l hl
    cases l with
    | nil => exact ⟨[], List.Perm.nil, rfl⟩
    | cons x xs => simp at hl
  | cons y h ih =>
    intro l hl
    obtain ⟨x, xs, rfl, he, hxs⟩ := List.map_eq_cons_iff.mp hl
    obtain ⟨ys, hperm, hmap⟩ := ih xs hxs
    exact ⟨x :: ys, hperm.cons x, by simp [he, hmap]⟩
  | swap y z tl =>
    intro l hl
    obtain ⟨x, xs, rfl, hx, hxs⟩ := List.map_eq_cons_iff.mp hl
    obtain ⟨v, vs, rfl, hv, hvs⟩ := List.map_eq_cons_iff.mp hxs
    exact ⟨v :: x :: vs, List.Perm.swap v x vs, by simp [hx, hv, hvs]⟩
  | trans h₁ h₂ ih₁ ih₂ =>
    intro l hl
    obtain ⟨u, hp, hu⟩ := ih₁ l hl
    obtain ⟨v, hq, hv⟩ := ih₂ u hu
    exact ⟨v, hp.trans hq, hv⟩

/-- The labels of each group are recovered exactly by forgetting the
original slot indices. Distinct slots with the same label stay distinct. -/
theorem indexed_groups {k : ℕ} (label : Fin k → ℕ) (out : Bins ℕ)
    (hperm : (flatten out).Perm (List.ofFn label)) :
    ∃ J₁ J₂ J₃ : List (Fin k),
      (List.finRange k).Perm (J₁ ++ J₂ ++ J₃) ∧
        J₁.map label = out.left ∧ J₂.map label = out.middle ∧ J₃.map label = out.right := by
  obtain ⟨J, hJ, hl⟩ := lift_perm label hperm.symm (List.finRange k) List.ofFn_eq_map.symm
  change J.map label = (out.left ++ out.middle) ++ out.right at hl
  obtain ⟨J₁₂, J₃, rfl, h₁₂, h₃⟩ := List.map_eq_append_iff.mp hl
  obtain ⟨J₁, J₂, rfl, h₁, h₂⟩ := List.map_eq_append_iff.mp h₁₂
  exact ⟨J₁, J₂, J₃, hJ, h₁, h₂, h₃⟩

private theorem box_mem_map {ι : Type*} (B : ι → Finset ℕ)
    (ps : ι → ℕ) (J : List ι) :
    J.map ps ∈ actualPrimeSlotBox B J ↔ ∀ i ∈ J, ps i ∈ B i := by
  induction J with
  | nil => simp [actualPrimeSlotBox]
  | cons a J ih =>
    constructor
    · intro h
      obtain ⟨ha, ht⟩ := box_cons B h
      intro i hi
      rcases List.mem_cons.mp hi with rfl | hi
      · exact ha
      · exact ih.mp ht i hi
    · intro h
      exact mem_image.mpr ⟨(ps a, J.map ps),
        mem_product.mpr ⟨h a (by simp), ih.mpr (fun i hi => h i (List.mem_cons_of_mem a hi))⟩, rfl⟩

private theorem box_eq_pi {k : ℕ} (B : Fin k → Finset ℕ) :
    actualPrimeSlotBox B (List.finRange k) = (Fintype.piFinset B).image List.ofFn := by
  have hmem (p : Fin k → ℕ) :
      List.ofFn p ∈ actualPrimeSlotBox B (List.finRange k) ↔ p ∈ Fintype.piFinset B := by
    rw [List.ofFn_eq_map, box_mem_map, Fintype.mem_piFinset]
    simp
  ext ps
  constructor
  · intro hs
    have hlen : ps.length = k := by
      simpa only [List.length_finRange] using actualPrimeSlotBox_length B (List.finRange k) ps hs
    let p : Fin k → ℕ := ps.get ∘ Fin.cast hlen.symm
    have heq : List.ofFn p = ps := by
      apply List.ext_getElem
      · simp [hlen]
      · intro i hi _
        simp only [List.getElem_ofFn, p, Function.comp_apply, Fin.cast_mk, List.get_eq_getElem]
    exact mem_image.mpr ⟨p, (hmem p).mp (heq.symm ▸ hs), heq⟩
  · rintro h
    obtain ⟨p, hp, rfl⟩ := mem_image.mp h
    exact (hmem p).mpr hp

private def tupleWeight {ι : Type*} (g : ι → ℕ → ℂ) (J : List ι) (ps : List ℕ) : ℂ :=
  (List.zipWith g J ps).prod

private theorem weight_ofFn {k : ℕ} (g : Fin k → ℕ → ℂ) (p : Fin k → ℕ) :
    tupleWeight g (List.finRange k) (List.ofFn p) = ∏ i, g i (p i) := by
  have hzip (J : List (Fin k)) : List.zipWith g J (J.map p) = J.map (fun i => g i (p i)) := by
    induction J with
    | nil => rfl
    | cons a J ih => simp [ih]
  rw [tupleWeight, List.ofFn_eq_map, hzip, ← List.ofFn_eq_map, List.prod_ofFn]

private theorem weight_norm {ι : Type*} (g : ι → ℕ → ℂ)
    (hg : ∀ i x, ‖g i x‖ = 1) (J : List ι) (ps : List ℕ) :
    ‖tupleWeight g J ps‖ = 1 := by
  induction J generalizing ps with
  | nil => simp [tupleWeight]
  | cons a J ih =>
    cases ps with
    | nil => simp [tupleWeight]
    | cons p ps =>
      simpa only [tupleWeight, List.zipWith_cons_cons, List.prod_cons, norm_mul, hg, one_mul]
        using ih ps

private theorem sum_box_cons {ι : Type*} (B : ι → Finset ℕ)
    (i : ι) (J : List ι) (F : List ℕ → ℂ) :
    (∑ ps ∈ actualPrimeSlotBox B (i :: J), F ps) =
      ∑ p ∈ B i, ∑ ps ∈ actualPrimeSlotBox B J, F (p :: ps) := by
  rw [actualPrimeSlotBox, Finset.sum_image]
  · exact Finset.sum_product _ _ _
  · intro a _ b _ h
    exact Prod.ext (List.cons.inj h).1 (List.cons.inj h).2

private theorem weighted_box_sum_perm {ι : Type*} (B : ι → Finset ℕ)
    (g : ι → ℕ → ℂ) {J K : List ι} (hp : J.Perm K) (F : ℕ → ℂ) :
    (∑ ps ∈ actualPrimeSlotBox B J, tupleWeight g J ps * F ps.prod) =
      ∑ ps ∈ actualPrimeSlotBox B K, tupleWeight g K ps * F ps.prod := by
  induction hp generalizing F with
  | nil => rfl
  | @cons a J K h ih =>
    rw [sum_box_cons, sum_box_cons]
    apply sum_congr rfl
    intro p _
    simp only [tupleWeight, List.zipWith_cons_cons, List.prod_cons, mul_assoc, ← mul_sum]
    congr 1
    exact ih (fun n => F (p*n))
  | swap a b J =>
    simp_rw [sum_box_cons, tupleWeight, List.zipWith_cons_cons, List.prod_cons]
    rw [sum_comm]
    apply sum_congr rfl
    intro p _
    apply sum_congr rfl
    intro q _
    apply sum_congr rfl
    intro ps _
    rw [show p * (q * ps.prod) = q * (p * ps.prod) by ac_rfl]
    ring
  | trans h₁ h₂ ih₁ ih₂ =>
    exact (ih₁ F).trans (ih₂ F)

private theorem weighted_box_sum_append {ι : Type*} (B : ι → Finset ℕ)
    (g : ι → ℕ → ℂ) (J K : List ι) (F : ℕ → ℂ) :
    (∑ ps ∈ actualPrimeSlotBox B (J ++ K), tupleWeight g (J ++ K) ps * F ps.prod) =
      ∑ ps ∈ actualPrimeSlotBox B J, ∑ qs ∈ actualPrimeSlotBox B K,
        tupleWeight g J ps * tupleWeight g K qs * F (ps.prod * qs.prod) := by
  induction J generalizing F with
  | nil => simp [actualPrimeSlotBox, tupleWeight]
  | cons a J ih =>
    rw [List.cons_append, sum_box_cons, sum_box_cons]
    apply sum_congr rfl
    intro p _
    simp only [tupleWeight, List.zipWith_cons_cons, List.prod_cons, mul_assoc, ← mul_sum]
    congr 1
    simpa only [Nat.mul_assoc, tupleWeight, mul_assoc, ← mul_sum] using ih (fun n => F (p*n))

/-- The normalized complex convolution for a single Fourier mode.
Each summand uses the phase of its own original slot. -/
def coefficient {ι : Type*} (B : ι → Finset ℕ)
    (g : ι → ℕ → ℂ) (J : List ι) (q : ℕ) : ℂ :=
  finiteProductMass (actualPrimeSlotBox B J) List.prod (tupleWeight g J) q / J.length.factorial

theorem norm_coefficient_le_one {ι : Type*} (B : ι → Finset ℕ)
    (g : ι → ℕ → ℂ) (J : List ι) (q : ℕ)
    (hB : ∀ i ∈ J, ∀ p ∈ B i, p.Prime) (hg : ∀ i p, ‖g i p‖ = 1) :
    ‖coefficient B g J q‖ ≤ 1 := by
  have hcount := actualPrimeTupleCoefficient_le_factorial (actualPrimeSlotBox B J) J.length q
    (actualPrimeSlotBox_length B J) (actualPrimeSlotBox_prime B J hB)
  have hM := norm_fibre_le (actualPrimeSlotBox B J) List.prod (tupleWeight g J) q J.length.factorial
    zero_le_one hcount (fun ps _ _ => (weight_norm g hg J ps).le)
  rw [coefficient, norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity : (0:ℝ) < J.length.factorial)]
  simpa only [one_mul, mul_one] using hM

private theorem sum_product_fibres {ι : Type*} (S : Finset ι) (p : ι → ℕ)
    (w : ι → ℂ) (F : ℕ → ℂ) :
    (∑ t ∈ S, w t * F (p t)) =
      ∑ n ∈ S.image p, finiteProductMass S p w n * F n := by
  rw [← sum_fiberwise_of_maps_to (fun t ht => mem_image_of_mem p ht) (fun t => w t * F (p t))]
  apply sum_congr rfl
  intro n _
  rw [finiteProductMass, ← sum_filter, sum_mul]
  apply sum_congr rfl
  intro t ht
  rw [(mem_filter.mp ht).2]

private theorem weighted_group_sum {ι : Type*} (B : ι → Finset ℕ)
    (g : ι → ℕ → ℂ) (J : List ι) (F : ℕ → ℂ) :
    (∑ ps ∈ actualPrimeSlotBox B J, tupleWeight g J ps * F ps.prod) =
      (J.length.factorial : ℂ) * ∑ n ∈ groupSupport B J, coefficient B g J n * F n := by
  rw [sum_product_fibres, mul_sum]
  apply sum_congr rfl
  intro n _
  rw [coefficient, ← mul_assoc, mul_comm (J.length.factorial : ℂ),
    div_mul_cancel₀ _ (by exact_mod_cast Nat.factorial_ne_zero J.length)]

/-- Exact three-group expansion of one separated complex mode on the
original indexed box, with the group factorials appearing once. -/
theorem three_group_mode {k : ℕ} (B : Fin k → Finset ℕ) (g : Fin k → ℕ → ℂ)
    (J₁ J₂ J₃ : List (Fin k)) (hJ : (List.finRange k).Perm (J₁ ++ J₂ ++ J₃)) (F : ℕ → ℂ) :
    (∑ p ∈ Fintype.piFinset B, (∏ i, g i (p i)) * F (∏ i, p i)) =
      ((J₁.length.factorial : ℂ) * J₂.length.factorial * J₃.length.factorial) *
        ∑ q₁ ∈ groupSupport B J₁, ∑ q₂ ∈ groupSupport B J₂, ∑ q₃ ∈ groupSupport B J₃,
          coefficient B g J₁ q₁ * coefficient B g J₂ q₂ * coefficient B g J₃ q₃ *
            F (q₁ * q₂ * q₃) := by
  calc
    _ = ∑ ps ∈ actualPrimeSlotBox B (List.finRange k), tupleWeight g (List.finRange k) ps * F ps.prod := by
      rw [box_eq_pi, sum_image (fun _ _ _ _ h => List.ofFn_injective h)]
      simp only [weight_ofFn, List.prod_ofFn]
    _ = ∑ ps ∈ actualPrimeSlotBox B J₁, ∑ qs ∈ actualPrimeSlotBox B J₂,
          ∑ rs ∈ actualPrimeSlotBox B J₃, tupleWeight g J₁ ps * tupleWeight g J₂ qs *
            tupleWeight g J₃ rs * F (ps.prod * qs.prod * rs.prod) := by
      rw [weighted_box_sum_perm B g hJ F, List.append_assoc, weighted_box_sum_append]
      apply sum_congr rfl
      intro ps _
      simp only [mul_assoc, ← mul_sum]
      congr 1
      simpa only [mul_assoc, ← mul_sum] using
        weighted_box_sum_append B g J₂ J₃ (fun n => F (ps.prod*n))
    _ = _ := by
      let D (J : List (Fin k)) : ℂ := J.length.factorial
      let F₃ (a b : ℕ) := ∑ c ∈ groupSupport B J₃, coefficient B g J₃ c * F (a*(b*c))
      let F₂ (a : ℕ) := ∑ b ∈ groupSupport B J₂, coefficient B g J₂ b * F₃ a b
      have h₃ (a b : ℕ) :
          (∑ rs ∈ actualPrimeSlotBox B J₃, tupleWeight g J₃ rs * F (a*(b*rs.prod))) =
            D J₃ * F₃ a b := weighted_group_sum B g J₃ (fun n => F (a*(b*n)))
      have h₂ (a : ℕ) :
          (∑ qs ∈ actualPrimeSlotBox B J₂, tupleWeight g J₂ qs * (D J₃ * F₃ a qs.prod)) =
            (D J₂ * D J₃) * F₂ a := by
        calc
          _ = D J₃ * ∑ qs ∈ actualPrimeSlotBox B J₂, tupleWeight g J₂ qs * F₃ a qs.prod := by
            rw [mul_sum]
            apply sum_congr rfl
            intro qs _
            ring
          _ = _ := by rw [weighted_group_sum B g J₂ (F₃ a)]; ring
      simp only [mul_assoc, ← mul_sum]
      simp_rw [h₃, h₂]
      calc
        _ = (D J₂ * D J₃) *
            ∑ ps ∈ actualPrimeSlotBox B J₁, tupleWeight g J₁ ps * F₂ ps.prod := by
          rw [mul_sum]
          apply sum_congr rfl
          intro ps _
          ring
        _ = _ := by
          rw [weighted_group_sum B g J₁ F₂]
          simp only [D, F₂, F₃]
          ring
open private groupSupport_rough from ImbalancedChen.P3BMarkedWholeBoxTensor

/-- The literal signed Rosser factor of the original word rank. -/
def signedSmall (N cap : ℕ) (w L : ℝ) (k a : ℕ) : ℂ :=
  (signAttachedCoefficient ((-1 : ℝ)^k)
    (actualSmallRosserMinus N cap w L a) (actualSmallRosserPlus N cap w L a) : ℂ)

private theorem signedSmall_norm_le (N cap : ℕ) (w L : ℝ) (k a : ℕ) :
    ‖signedSmall N cap w L k a‖ ≤ 1 := by
  rw [signedSmall, Complex.norm_real, Real.norm_eq_abs]
  exact abs_signAttachedCoefficient_le_one (by simp [abs_pow])
    (actualSmallRosserMinus_abs_le_one N cap w L a) (actualSmallRosserPlus_abs_le_one N cap w L a)

private theorem signedSmall_active {N cap k a : ℕ} {w L : ℝ}
    (ha : signedSmall N cap w L k a ≠ 0) :
    a ∈ actualSmallRosserSupport N cap w ∧ (a : ℝ) < L := by
  have h : signAttachedCoefficient ((-1 : ℝ)^k)
    (actualSmallRosserMinus N cap w L a) (actualSmallRosserPlus N cap w L a) ≠ 0 := by
    intro heq
    exact ha (by simp [signedSmall, heq])
  simp only [signAttachedCoefficient, mul_ne_zero_iff] at h
  split_ifs at h with hp
  · exact ⟨(actualSmallRosserPlus_active h.2).1, (actualSmallRosserPlus_active h.2).2.1⟩
  · exact ⟨(actualSmallRosserMinus_active h.2).1, (actualSmallRosserMinus_active h.2).2.1⟩

/-- Only the third group gets the original signed small factor. -/
def attachedCoefficient {ι : Type*} (B : ι → Finset ℕ)
    (g : ι → ℕ → ℂ) (J : List ι) (N cap : ℕ) (w L : ℝ) (k : ℕ) (q : ℕ) : ℂ :=
  finiteProductMass (actualSmallRosserSupport N cap w ×ˢ groupSupport B J)
    (fun t => t.1 * t.2) (fun t => signedSmall N cap w L k t.1 * coefficient B g J t.2) q

theorem norm_attached_coefficient_le_one {ι : Type*} (B : ι → Finset ℕ)
    (g : ι → ℕ → ℂ) (J : List ι) (N cap : ℕ) (w L : ℝ) (k q : ℕ)
    (hB : ∀ i ∈ J, ∀ p ∈ B i, p.Prime ∧ w ≤ (p : ℝ))
    (hg : ∀ i p, ‖g i p‖ = 1) :
    ‖attachedCoefficient B g J N cap w L k q‖ ≤ 1 := by
  have hcard : ((actualSmallRosserSupport N cap w ×ˢ groupSupport B J).filter
      (fun t => t.1 * t.2 = q)).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨ha, hqa⟩ := mem_filter.mp ha
    obtain ⟨hb, hqb⟩ := mem_filter.mp hb
    obtain ⟨ha₁, ha₂⟩ := mem_product.mp ha
    obtain ⟨hb₁, hb₂⟩ := mem_product.mp hb
    exact smallRough_factorization_unique
      (actualSmallRosserSupport_smallPrimeSupportedAt N cap w ha₁)
      (groupSupport_rough B J hB ha₂)
      (actualSmallRosserSupport_smallPrimeSupportedAt N cap w hb₁)
      (groupSupport_rough B J hB hb₂) (hqa.trans hqb.symm)
  unfold attachedCoefficient
  convert norm_fibre_le _ _ _ q 1 zero_le_one hcard ?_ using 1
  · norm_num
  · intro t _ _
    rw [norm_mul]
    exact (mul_le_mul (signedSmall_norm_le N cap w L k t.1)
      (norm_coefficient_le_one B g J t.2 (fun i hi p hp => (hB i hi p hp).1) hg)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

private theorem sum_attached_coefficient {ι : Type*} (B : ι → Finset ℕ)
    (g : ι → ℕ → ℂ) (J : List ι) (N cap : ℕ) (w L : ℝ) (k : ℕ) (F : ℕ → ℂ) :
    (∑ a ∈ actualSmallRosserSupport N cap w, ∑ q ∈ groupSupport B J,
      signedSmall N cap w L k a * coefficient B g J q * F (a*q)) =
        ∑ q ∈ attachedGroupSupport B J N cap w, attachedCoefficient B g J N cap w L k q * F q := by
  calc
    _ = ∑ t ∈ actualSmallRosserSupport N cap w ×ˢ groupSupport B J,
        signedSmall N cap w L k t.1 * coefficient B g J t.2 * F (t.1*t.2) :=
      (sum_product _ _ (fun t : ℕ × ℕ =>
        signedSmall N cap w L k t.1 * coefficient B g J t.2 * F (t.1*t.2))).symm
    _ = _ := sum_product_fibres _ _ _ F

private theorem three_group_mode_attached {k : ℕ} (B : Fin k → Finset ℕ)
    (g : Fin k → ℕ → ℂ) (J₁ J₂ J₃ : List (Fin k)) (hJ : (List.finRange k).Perm (J₁ ++ J₂ ++ J₃))
    (N cap : ℕ) (w L : ℝ) (F : ℕ → ℂ) :
    (∑ a ∈ actualSmallRosserSupport N cap w, ∑ p ∈ Fintype.piFinset B,
      (∏ i, g i (p i)) * (signedSmall N cap w L k a * F (a * ∏ i, p i))) =
      ((J₁.length.factorial : ℂ) * J₂.length.factorial * J₃.length.factorial) *
        ∑ q₁ ∈ groupSupport B J₁, ∑ q₂ ∈ groupSupport B J₂,
          ∑ q₃ ∈ attachedGroupSupport B J₃ N cap w,
            coefficient B g J₁ q₁ * coefficient B g J₂ q₂ *
              attachedCoefficient B g J₃ N cap w L k q₃ * F (q₁ * q₂ * q₃) := by
  let M : ℂ := ((J₁.length.factorial : ℂ) * J₂.length.factorial * J₃.length.factorial)
  calc
    _ = M * ∑ a ∈ actualSmallRosserSupport N cap w,
        ∑ q₁ ∈ groupSupport B J₁, ∑ q₂ ∈ groupSupport B J₂, ∑ d ∈ groupSupport B J₃,
          coefficient B g J₁ q₁ * coefficient B g J₂ q₂ * coefficient B g J₃ d *
            (signedSmall N cap w L k a * F (a * (q₁*q₂*d))) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro a _
      exact three_group_mode B g J₁ J₂ J₃ hJ (fun n => signedSmall N cap w L k a * F (a*n))
    _ = _ := by
      congr 1
      rw [sum_comm]
      apply sum_congr rfl
      intro q₁ _
      rw [sum_comm]
      apply sum_congr rfl
      intro q₂ _
      simp only [mul_assoc, ← mul_sum]
      congr 1
      congr 1
      rw [← sum_attached_coefficient B g J₃ N cap w L k (fun q => F (q₁*(q₂*q)))]
      apply sum_congr rfl
      intro a _
      apply sum_congr rfl
      intro d _
      rw [show a * (q₁ * (q₂ * d)) = q₁ * (q₂ * (a * d)) by ac_rfl]
      ring

open ActualCompactWordCoefficient ActualCompactWordFourier ActualCompactWWordMedium
open U1011OriginalFifteenMediumNumericGates (NumericGates)
open private exists_three_cons from ImbalancedChen.P3BActualCompactWordCoefficient
open scoped Topology

private theorem box_mono_labels {ι : Type*} (B : ι → Finset ℕ)
    (P : ℕ → Finset ℕ) (label : ι → ℕ) (J : List ι)
    (hB : ∀ i, B i ⊆ P (label i)) :
    actualPrimeSlotBox B J ⊆ actualPrimeSlotBox P (J.map label) := by
  induction J with
  | nil => simp [actualPrimeSlotBox]
  | cons i J ih =>
    intro ps hps
    obtain ⟨⟨p, qs⟩, h, rfl⟩ := mem_image.mp hps
    obtain ⟨hp, hqs⟩ := mem_product.mp h
    exact mem_image.mpr ⟨(p, qs), mem_product.mpr ⟨hB i hp, ih hqs⟩, rfl⟩

private theorem group_ceiling {ι : Type*} (B : ι → Finset ℕ)
    (key : ι → ℕ) (J : List ι) (hB : ∀ i, ∀ p ∈ B i, p ≤ key i)
    {q : ℕ} (hq : q ∈ groupSupport B J) :
    (q : ℝ) ≤ wp (fun i => (key i : ℝ)) J := by
  obtain ⟨ps, hps, rfl⟩ := mem_image.mp hq
  have h := actualPrimeSlotBox_prod_le_upper B key J (fun i _ p hp => hB i p hp) ps hps
  have hr : (ps.prod : ℝ) ≤ ((J.map key).prod : ℝ) := by exact_mod_cast h
  simpa only [← actualNatList_cast_prod (J.map key), List.map_map, Function.comp_def, wp] using hr

theorem attached_coefficient_active {ι : Type*} {B : ι → Finset ℕ} {g : ι → ℕ → ℂ}
    {J : List ι} {N cap k q : ℕ} {w L : ℝ}
    (h : attachedCoefficient B g J N cap w L k q ≠ 0) :
    ∃ a d : ℕ, a ∈ actualSmallRosserSupport N cap w ∧ (a : ℝ) < L ∧
      d ∈ groupSupport B J ∧ q = a*d := by
  unfold attachedCoefficient finiteProductMass at h
  obtain ⟨⟨a,d⟩, hp, hn⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨ha,hd⟩ := mem_product.mp hp
  by_cases hq : a*d = q
  · simp only [hq, if_true, mul_ne_zero_iff] at hn
    exact ⟨a,d,ha,(signedSmall_active hn.1).2,hd,hq.symm⟩
  · simp [hq] at hn

private theorem cell_word_squarefree {N cap m a : ℕ} {w z : ℝ}
    {j : ActualExtendedThirdDyadicLabel m} {ps : List ℕ}
    (hword : ps ∈ cellWords m N (roughPrimeUniverse N cap w z) j)
    (ha : a ∈ actualSmallRosserSupport N cap w) :
    Squarefree (a * ps.prod) := by
  have hs := List.mem_sublists.mp (List.mem_toFinset.mp (mem_filter.mp hword).1)
  have hord := (roughPrimeUniverse_pairwise_gt N cap w z).sublist hs
  have hprime (p : ℕ) (hp : p ∈ ps) := mem_roughPrimeUniverse_prime (hs.subset hp)
  have hr : RoughPrimeSupportedAt w ps.prod := by
    refine ⟨(List.prod_pos (fun p hp => (hprime p hp).pos)).ne', ?_⟩
    intro p hp
    have hmem := (Nat.primeFactorsList_unique rfl hprime).mem_iff.mpr
      (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hp)
    exact mem_roughPrimeUniverse_lower (hs.subset hmem)
  apply (Nat.squarefree_mul (smallPrimeSupportedAt_coprime_roughPrimeSupportedAt
    (actualSmallRosserSupport_smallPrimeSupportedAt N cap w ha) hr)).mpr
  exact ⟨actualSmallRosserSupport_squarefree N cap w ha, actualPrimeVector_squarefree ps hprime hord.nodup⟩

private theorem modulus_ceiling {k m N : ℕ} {e mesh epsilon : ℝ}
    (hN : 1 < N) (he : 0 < e) (hm : 0 ≤ mesh) (heps : epsilon ≤ e / 128)
    {j : ActualExtendedThirdDyadicLabel m} (p label : Fin k → ℕ)
    (hfine : ∀ i, p i ∈ actualPrimeFineLabelFinset N mesh (label i))
    (hwidth : mesh * ((k : ℝ) + 1) ≤ e / 2)
    (hfit : wordFitsCell e m N j (List.ofFn p)) :
    (N : ℝ)^epsilon * wp (fun l => (actualPrimeFineLabelIntegerUpper N mesh l : ℝ)) (List.ofFn label) < N := by
  have hNr : 1 < (N : ℝ) := by exact_mod_cast hN
  have hNp := zero_lt_one.trans hNr
  have hpows := prod_le_prod (s := (Finset.univ : Finset (Fin k)))
    (f := fun i => (actualPrimeFineLabelIntegerUpper N mesh (label i) : ℝ))
    (g := fun i => (N : ℝ)^mesh * (p i : ℝ))
    (fun i _ => Nat.cast_nonneg _) (fun i _ => fine_key_inflation (Nat.zero_lt_of_lt hN) (hfine i))
  have hprod : wp (fun l => (actualPrimeFineLabelIntegerUpper N mesh l : ℝ)) (List.ofFn label) ≤
      (N : ℝ)^(mesh*(k : ℝ)) * ((List.ofFn p).prod : ℝ) := by
    calc
      _ ≤ ∏ i, (N : ℝ)^mesh * (p i : ℝ) := by
        simpa only [wp, List.map_ofFn, List.prod_ofFn, Function.comp_def] using hpows
      _ = _ := by
        rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, Real.rpow_mul_natCast hNp.le,
          List.prod_ofFn, Nat.cast_prod]
  have hsize : (N : ℝ)^epsilon * (N : ℝ)^(mesh*(k : ℝ)) *
      (N : ℝ)^actualExtendedThirdPhysicalLevel e m j < N := by
    rw [← Real.rpow_add hNp, ← Real.rpow_add hNp]
    have hlevel : actualExtendedThirdPhysicalLevel e m j ≤ thirdPrefixTheta - 2*e :=
      thirdPrefixBufferedCap_le_root _ _
    exact (Real.rpow_lt_rpow_of_exponent_lt hNr
      (show epsilon + mesh*(k : ℝ) + actualExtendedThirdPhysicalLevel e m j < 1 by
        norm_num [thirdPrefixTheta] at hlevel
        linarith)).trans_le (Real.rpow_one (N : ℝ)).le
  calc
    _ ≤ (N : ℝ)^epsilon * ((N : ℝ)^(mesh*(k : ℝ)) * ((List.ofFn p).prod : ℝ)) :=
      mul_le_mul_of_nonneg_left hprod (Real.rpow_nonneg hNp.le _)
    _ ≤ (N : ℝ)^epsilon * (N : ℝ)^(mesh*(k : ℝ)) * (N : ℝ)^actualExtendedThirdPhysicalLevel e m j := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left hfit.1.le (by positivity)
    _ < _ := hsize

/-- The literal signed compact word box is the sum of normalized
three-factor modes on the original slot partition. The physical squarefree
test stays on the complete modulus. The four Medium size tests and the
strict full-modulus ceiling hold for the same factor endpoints. -/
theorem eventually_signed_compact_word_box_tensor (k : ℕ) (hk : 3 ≤ k)
    {e h mesh epsilon ζ κ C : ℝ} {m : ℕ}
    (he₀ : 0 < e) (he : e ≤ 1 / 384) (hm : actualExtendedThirdDyadicStep m ≤ e / 32)
    (hmesh₀ : 0 ≤ mesh) (hmesh : mesh ≤ e / 64)
    (hε₀ : 0 ≤ epsilon) (hε : epsilon ≤ e / 128)
    (hζ : 0 < ζ) (hζmax : ζ ≤ e / 128) (hC : 0 < C)
    (hk₀ : 0 ≤ κ) (hk' : κ ≤ (ζ / 2000) / 200) :
    ∃ Cmode : ℝ, 1 ≤ Cmode ∧ ∃ S : WordCut k → ℕ, ∀ᶠ N : ℕ in atTop,
      ∀ {x U : ℝ} {cap : ℕ}, 1 < x → x ≤ C * N → (N : ℝ) ≤ x ^ (1 + κ) →
      x ^ (2 * ζ) ≤ U → U ≤ x ^ (1 / 3 + ζ / 2) →
      ∀ (j : ActualExtendedThirdDyadicLabel m), j ∈ actualExtendedThirdCompactCells e h m →
      ∀ (label : Fin k → ℕ) (B : Fin k → Finset ℕ),
      let w := (N : ℝ)^epsilon^2
      let L := (N : ℝ)^epsilon
      let carrier := roughPrimeUniverse N cap w ((N : ℝ)^thirdPrefixRho)
      let T := Fintype.piFinset B
      let W := (cellWords m N carrier j).filter (fun ps => ps ∈ T.image List.ofFn)
      mesh * ((k : ℝ) + 1) ≤ e / 2 →
      (∀ i, B i ⊆ actualPrimeFineLabelFinset N mesh (label i)) →
      (∀ i, ∀ p ∈ B i, p ∈ carrier) →
      (∀ i : Fin 3, ∀ p ∈ B (Fin.castLE hk i),
        Real.log (p : ℝ) / Real.log N ∈
          Set.Ico (actualExtendedThirdDyadicLo m j i) (actualExtendedThirdDyadicHi m j i)) →
      (W.filter (wordFitsCell e m N j)).Nonempty →
      ∃ J₁ J₂ J₃ : List (Fin k), (List.finRange k).Perm (J₁ ++ J₂ ++ J₃) ∧
        ∃ c : Mode S N → ℂ, ∃ g : Mode S N → Fin k → ℕ → ℂ,
        let key := fun i => (actualPrimeFineLabelIntegerUpper N mesh (label i) : ℝ)
        let E₁ := wp key J₁
        let E₂ := wp key J₂
        let E₃ := L * wp key J₃
        let P₁ := groupSupport B J₁
        let P₂ := groupSupport B J₂
        let P₃ := attachedGroupSupport B J₃ N cap w
        let γ₁ := fun r => coefficient B (g r) J₁
        let γ₂ := fun r => coefficient B (g r) J₂
        let γ₃ := fun r => attachedCoefficient B (g r) J₃ N cap w L k
        (∑ r, ‖c r‖) ≤ (Cmode * (1 + Real.log N))^(2*k+1) ∧
        1 ≤ E₁ ∧ 1 ≤ E₂ ∧ 1 ≤ E₃ ∧ NumericGates N x U E₁ E₂ E₃ (ζ / 2000) ∧
        E₁ * E₂ * E₃ < N ∧
        (∀ r q, ‖γ₁ r q‖ ≤ 1 ∧ ‖γ₂ r q‖ ≤ 1 ∧ ‖γ₃ r q‖ ≤ 1) ∧
        (∀ q ∈ P₁, RoughPrimeSupportedAt w q ∧ q.Coprime N ∧ (q : ℝ) ≤ E₁) ∧
        (∀ q ∈ P₂, RoughPrimeSupportedAt w q ∧ q.Coprime N ∧ (q : ℝ) ≤ E₂) ∧
        (∀ r q, γ₃ r q ≠ 0 → q ∈ P₃ ∧ 0 < q ∧ q.Coprime N ∧ (q : ℝ) ≤ E₃ ∧
          ∃ a d : ℕ, q = a*d ∧ Squarefree a ∧ RoughPrimeSupportedAt w d) ∧
        ∀ F : ℕ → ℂ,
          (∑ a ∈ actualSmallRosserSupport N cap w, ∑ ps ∈ W,
            if wordFitsCell e m N j ps then signedSmall N cap w L ps.length a * F (a*ps.prod) else 0) =
          ((J₁.length.factorial : ℂ) * J₂.length.factorial * J₃.length.factorial) *
            ∑ r, c r * ∑ a ∈ P₁, ∑ b ∈ P₂, ∑ d ∈ P₃,
              γ₁ r a * γ₂ r b * γ₃ r d *
                (if Squarefree (a*b*d) then F (a*b*d) else 0) := by
  obtain ⟨Cmode, hCmode, S, hmode⟩ := sum_signed_compact_word_box_modes k hk
  refine ⟨Cmode, hCmode, S, ?_⟩
  have hgeom := eventually_actual_compact_word_medium (h := h)
    he₀ he hm hmesh₀ hmesh hε₀ hε hζ hζmax hC hk₀ hk'
  filter_upwards [eventually_ge_atTop (2 : ℕ), hgeom] with N hN₀ hgeom
  intro x U cap hx hxN hNx hUlo hUhi j hj label B w L carrier T W hwidth hB hf hfirst hocc
  have hN : 1 < N := hN₀
  obtain ⟨ps,hps⟩ := hocc
  obtain ⟨hW,hfit⟩ := mem_filter.mp hps
  obtain ⟨hword,himage⟩ := mem_filter.mp hW
  obtain ⟨p,hpT,hp⟩ := mem_image.mp himage
  have hlen : 3 ≤ ps.length := (mem_filter.mp hword).2.1
  have hlabelLen : 3 ≤ (List.ofFn label).length := by simpa only [List.length_ofFn] using hk
  have hfine : ps ∈ actualPrimeSlotBox (actualPrimeFineLabelFinset N mesh) (List.ofFn label) := by
    rw [List.ofFn_eq_map]
    apply box_mono_labels B (actualPrimeFineLabelFinset N mesh) label _ hB
    rwa [box_eq_pi]
  obtain ⟨p₀,p₁,p₂,tail,hpshape⟩ := exists_three_cons hlen
  obtain ⟨l₀,l₁,l₂,rest,hlshape⟩ := exists_three_cons hlabelLen
  have hgeom₀ := hgeom (cap := cap) hx hxN hNx hUlo hUhi hj ![p₀,p₁,p₂] ![l₀,l₁,l₂] tail rest
    (by
      change mesh * (((l₀ :: l₁ :: l₂ :: rest).length : ℝ) + 1) ≤ e / 2
      rwa [← hlshape, List.length_ofFn])
    (by change p₀ :: p₁ :: p₂ :: tail ∈ cellWords m N carrier j; rwa [← hpshape])
    (by change wordFitsCell e m N j (p₀ :: p₁ :: p₂ :: tail); rwa [← hpshape])
    (by
      change p₀ :: p₁ :: p₂ :: tail ∈
        actualPrimeSlotBox (actualPrimeFineLabelFinset N mesh) (l₀ :: l₁ :: l₂ :: rest)
      rwa [← hpshape, ← hlshape])
  obtain ⟨out,hperm,hE₁,hE₂,hE₃,hnum,_⟩ := hgeom₀
  change (flatten out).Perm (l₀ :: l₁ :: l₂ :: rest) at hperm
  rw [← hlshape] at hperm
  obtain ⟨J₁,J₂,J₃,hJ,hJ₁,hJ₂,hJ₃⟩ := indexed_groups label out hperm
  obtain ⟨c,g,hc,hg,hEq⟩ := hmode hN j B hf hfirst
  refine ⟨J₁,J₂,J₃,hJ,c,g,?_⟩
  intro key E₁ E₂ E₃ P₁ P₂ P₃ γ₁ γ₂ γ₃
  let u (l : ℕ) := (actualPrimeFineLabelIntegerUpper N mesh l : ℝ)
  have hkey (J : List (Fin k)) : wp key J = wp u (J.map label) := by
    simp only [wp, List.map_map, Function.comp_def, key, u]
  have h₁ : E₁ = wp u out.left := (hkey J₁).trans (congrArg (wp u) hJ₁)
  have h₂ : E₂ = wp u out.middle := (hkey J₂).trans (congrArg (wp u) hJ₂)
  have h₃ : E₃ = L * wp u out.right := by rw [show E₃ = L * wp key J₃ from rfl, hkey J₃, hJ₃]
  have hcap : E₁ * E₂ * E₃ < (N : ℝ) := by
    have hu : wp u (List.ofFn label) = wp u out.left * wp u out.middle * wp u out.right := by
      simpa only [flatten, wp, List.map_append, List.prod_append] using (hperm.symm.map u).prod_eq
    have hbound := modulus_ceiling hN he₀ hmesh₀ hε p label
      (fun i => hB i (Fintype.mem_piFinset.mp hpT i)) hwidth (hp.symm ▸ hfit)
    change L * wp u (List.ofFn label) < (N : ℝ) at hbound
    rw [hu] at hbound
    calc
      E₁ * E₂ * E₃ = L * (wp u out.left * wp u out.middle * wp u out.right) := by
        rw [h₁,h₂,h₃]
        ring
      _ < N := hbound
  have hrough (i : Fin k) (q : ℕ) (hq : q ∈ B i) : q.Prime ∧ w ≤ (q : ℝ) :=
    ⟨mem_roughPrimeUniverse_prime (hf i q hq), mem_roughPrimeUniverse_lower (hf i q hq)⟩
  have hcop (i : Fin k) (q : ℕ) (hq : q ∈ B i) : q.Coprime N :=
    (hrough i q hq).1.coprime_iff_not_dvd.mpr (mem_roughPrimeUniverse_not_dvd (hf i q hq))
  have hup (i : Fin k) (q : ℕ) (hq : q ∈ B i) : q ≤ actualPrimeFineLabelIntegerUpper N mesh (label i) :=
    actualPrimeFineLabelFinset_le_integerUpper (hB i hq)
  have hgrp (J : List (Fin k)) (q : ℕ) (hq : q ∈ groupSupport B J) :
      RoughPrimeSupportedAt w q ∧ q.Coprime N ∧ (q : ℝ) ≤ wp key J :=
    ⟨groupSupport_rough B J (fun i _ => hrough i) hq,
      groupSupport_coprime_target B J N (fun i _ => hcop i) hq, group_ceiling B _ J hup hq⟩
  have hnorm (r : Mode S N) (q : ℕ) :
      ‖γ₁ r q‖ ≤ 1 ∧ ‖γ₂ r q‖ ≤ 1 ∧ ‖γ₃ r q‖ ≤ 1 :=
    ⟨norm_coefficient_le_one B (g r) J₁ q (fun i _ p h => (hrough i p h).1) (hg r),
      norm_coefficient_le_one B (g r) J₂ q (fun i _ p h => (hrough i p h).1) (hg r),
      norm_attached_coefficient_le_one B (g r) J₃ N cap w L k q (fun i _ => hrough i) (hg r)⟩
  refine ⟨hc, h₁.symm ▸ hE₁, h₂.symm ▸ hE₂, h₃.symm ▸ hE₃,
    by rwa [h₁,h₂,h₃], hcap, hnorm, hgrp J₁, hgrp J₂, ?_, ?_⟩
  · intro r q hq
    obtain ⟨a,d,ha,haL,hd,rfl⟩ := attached_coefficient_active hq
    obtain ⟨hr,hcopd,hdsize⟩ := hgrp J₃ d hd
    have ha0 := Nat.pos_of_mem_divisors ha
    have hbound : (a : ℝ)*(d : ℝ) ≤ E₃ :=
      mul_le_mul haL.le hdsize (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    exact ⟨mem_image.mpr ⟨(a,d), mem_product.mpr ⟨ha,hd⟩,rfl⟩,
      Nat.mul_pos ha0 (Nat.pos_of_ne_zero hr.1),
      (actualSmallRosserSupport_coprime_target N cap w ha).mul_left hcopd,
      by exact_mod_cast hbound, a,d,rfl,actualSmallRosserSupport_squarefree N cap w ha,hr⟩
  · intro F
    let H (q : ℕ) := if Squarefree q then F q else 0
    let A := actualSmallRosserSupport N cap w
    calc
      _ = ∑ a ∈ A, ∑ ps ∈ W,
          if wordFitsCell e m N j ps then signedSmall N cap w L ps.length a * H (a*ps.prod) else 0 := by
        apply sum_congr rfl
        intro a ha
        apply sum_congr rfl
        intro ps hps
        have hs := cell_word_squarefree (mem_filter.mp hps).1 ha
        simp only [H, if_pos hs]
      _ = ∑ a ∈ A, ∑ r, c r * ∑ p ∈ T,
          (∏ i, g r i (p i)) * (signedSmall N cap w L k a * H (a * ∏ i, p i)) := by
        apply sum_congr rfl
        intro a _
        exact hEq a H
      _ = _ := by
        rw [sum_comm, mul_sum]
        apply sum_congr rfl
        intro r _
        rw [← mul_sum, three_group_mode_attached B (g r) J₁ J₂ J₃ hJ N cap w L H]
        change _ = _ * (c r * ∑ a ∈ P₁, ∑ b ∈ P₂, ∑ d ∈ P₃,
          γ₁ r a * γ₂ r b * γ₃ r d * H (a*b*d))
        ring

end
end ImbalancedChen.P5Z.ActualCompactWeightedSlots
