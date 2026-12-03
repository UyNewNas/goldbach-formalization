import ImbalancedChen.P5U6ManuscriptPhysical

/-! Push the original sixth-row physical coefficient to complete moduli.
The original prime bands and the small/rough supports give unit multiplicity. -/

namespace ImbalancedChen.P5U6CausalLevelGeometry

noncomputable section
open scoped Classical BigOperators
open P5SelectedMaskTransport (sixthSupport)
open P5CausalPrimeCorrectionPayment (Active cutoff)

abbrev ManuscriptMark := Σ _ : ℕ × ℕ, ℕ

def manuscriptMarks (N : ℕ) (precision : ℝ) (E : ℕ × ℕ → Prop)
    (policy : (ℕ × ℕ) → List ℕ → Bool) : Finset ManuscriptMark :=
  (manuscriptRows N E).sigma fun t =>
    Active (policy t) N (Nat.ceil (cutoff N))
      (attachedSmallCutoff N precision t) (cutoff N) (attachedSmallLevel N precision t)

def manuscriptModulus (m : ManuscriptMark) : ℕ :=
  (m.1.1 * m.1.2) * m.2

def manuscriptMarkCoefficient (N : ℕ) (precision : ℝ)
    (policy : (ℕ × ℕ) → List ℕ → Bool) (m : ManuscriptMark) : ℝ :=
  actualLowerSmallRoughRho (policy m.1) N (Nat.ceil (cutoff N))
    (attachedSmallCutoff N precision m.1) (cutoff N) (attachedSmallLevel N precision m.1) m.2

def manuscriptModuli (N : ℕ) (precision : ℝ) (E : ℕ × ℕ → Prop)
    (policy : (ℕ × ℕ) → List ℕ → Bool) : Finset ℕ :=
  (manuscriptMarks N precision E policy).image manuscriptModulus

def manuscriptModulusCoefficient (N : ℕ) (precision : ℝ) (E : ℕ × ℕ → Prop)
    (policy : (ℕ × ℕ) → List ℕ → Bool) (q : ℕ) : ℝ :=
  ∑ m ∈ (manuscriptMarks N precision E policy).filter (fun m => manuscriptModulus m = q),
    manuscriptMarkCoefficient N precision policy m

/-- Each active complete modulus determines its original pair and its
attached divisor, even when the small cutoff varies between rows. -/
theorem manuscriptModulus_injOn {N : ℕ} (hN : 1 < N) {precision : ℝ}
    (he : 0 < precision) (he8 : precision < 1 / 8) (E : ℕ × ℕ → Prop)
    (policy : (ℕ × ℕ) → List ℕ → Bool) :
    Set.InjOn manuscriptModulus (manuscriptMarks N precision E policy : Set ManuscriptMark) := by
  intro m hm k hk hprod
  obtain ⟨hmrow, hmActive⟩ := Finset.mem_sigma.mp hm
  obtain ⟨hkrow, hkActive⟩ := Finset.mem_sigma.mp hk
  have hmSixth := (Finset.mem_filter.mp hmrow).1
  have hkSixth := (Finset.mem_filter.mp hkrow).1
  have hmRough := P5CausalRhoQuotientBridge.row_multiplier_rough hmSixth
  have hkRough := P5CausalRhoQuotientBridge.row_multiplier_rough hkSixth
  have hmSmall := (manuscriptRows_attachment_gates hN he he8 hmrow).2.2
  have hkSmall := (manuscriptRows_attachment_gates hN he he8 hkrow).2.2
  have hmk := P5CausalRhoQuotientBridge.moduli_coprime_multiplier (policy k.1) N
    (Nat.ceil (cutoff N)) (m.1.1 * m.1.2) _ _ hkSmall hmRough (Finset.mem_filter.mp hkActive).1
  have hkm := P5CausalRhoQuotientBridge.moduli_coprime_multiplier (policy m.1) N
    (Nat.ceil (cutoff N)) (k.1.1 * k.1.2) _ _ hmSmall hkRough (Finset.mem_filter.mp hmActive).1
  change (m.1.1 * m.1.2) * m.2 = (k.1.1 * k.1.2) * k.2 at hprod
  have hb : m.1.1 * m.1.2 = k.1.1 * k.1.2 := Nat.dvd_antisymm
    (hmk.dvd_of_dvd_mul_right (hprod ▸ dvd_mul_right (m.1.1 * m.1.2) m.2))
    (hkm.dvd_of_dvd_mul_right (hprod.symm ▸ dvd_mul_right (k.1.1 * k.1.2) k.2))
  have hrow := chenY6PrimeSelector_multiplier_injOn N _ _ _ hmSixth hkSixth hb
  have hdiv : m.2 = k.2 :=
    Nat.eq_of_mul_eq_mul_left (zero_lt_one.trans (chenY6PrimeSelector_sieve_data hmSixth).1)
      (by simpa only [hrow] using hprod)
  exact Sigma.ext hrow (heq_of_eq hdiv)

theorem manuscriptModulusCoefficient_at_mark {N : ℕ} (hN : 1 < N) {precision : ℝ}
    (he : 0 < precision) (he8 : precision < 1 / 8) {E : ℕ × ℕ → Prop}
    {policy : (ℕ × ℕ) → List ℕ → Bool} {m : ManuscriptMark}
    (hm : m ∈ manuscriptMarks N precision E policy) :
    manuscriptModulusCoefficient N precision E policy (manuscriptModulus m) =
      manuscriptMarkCoefficient N precision policy m := by
  unfold manuscriptModulusCoefficient
  have hmF : m ∈ (manuscriptMarks N precision E policy).filter
      (fun k => manuscriptModulus k = manuscriptModulus m) := Finset.mem_filter.mpr ⟨hm, rfl⟩
  apply Finset.sum_eq_single_of_mem m hmF
  intro k hk hne
  obtain ⟨hk, hfibre⟩ := Finset.mem_filter.mp hk
  exact (hne (manuscriptModulus_injOn hN he he8 E policy hk hm hfibre)).elim

theorem manuscriptModulusCoefficient_ne_zero_iff {N : ℕ} (hN : 1 < N) {precision : ℝ}
    (he : 0 < precision) (he8 : precision < 1 / 8) {E : ℕ × ℕ → Prop}
    {policy : (ℕ × ℕ) → List ℕ → Bool} {q : ℕ} :
    manuscriptModulusCoefficient N precision E policy q ≠ 0 ↔ q ∈ manuscriptModuli N precision E policy := by
  constructor
  · intro hq
    by_contra hmissing
    have hempty : (manuscriptMarks N precision E policy).filter (fun m => manuscriptModulus m = q) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro m hm
      obtain ⟨hm, heq⟩ := Finset.mem_filter.mp hm
      exact hmissing (Finset.mem_image.mpr ⟨m, hm, heq⟩)
    exact hq (by simp only [manuscriptModulusCoefficient, hempty, Finset.sum_empty])
  · intro hq
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hq
    rw [manuscriptModulusCoefficient_at_mark hN he he8 hm]
    exact (Finset.mem_filter.mp (Finset.mem_sigma.mp hm).2).2

theorem manuscriptModulusCoefficient_abs_le_one {N : ℕ} (hN : 1 < N) {precision : ℝ}
    (he : 0 < precision) (he8 : precision < 1 / 8) {E : ℕ × ℕ → Prop}
    {policy : (ℕ × ℕ) → List ℕ → Bool} (q : ℕ) :
    |manuscriptModulusCoefficient N precision E policy q| ≤ 1 := by
  by_cases hq : q ∈ manuscriptModuli N precision E policy
  · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hq
    rw [manuscriptModulusCoefficient_at_mark hN he he8 hm]
    exact actualLowerSmallRoughRho_abs_le_one _ _ _ _ _ _ _
  · rw [not_ne_iff.mp (mt (manuscriptModulusCoefficient_ne_zero_iff hN he he8).mp hq), abs_zero]
    exact zero_le_one

theorem manuscriptModuli_squarefree_coprime {N : ℕ} (hN : 1 < N) {precision : ℝ}
    (he : 0 < precision) (he8 : precision < 1 / 8) {E : ℕ × ℕ → Prop}
    {policy : (ℕ × ℕ) → List ℕ → Bool} {q : ℕ}
    (hq : q ∈ manuscriptModuli N precision E policy) :
    Squarefree q ∧ Nat.Coprime q N := by
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨ht, hk⟩ := Finset.mem_sigma.mp hm
  have ht' := (Finset.mem_filter.mp ht).1
  have hk' := (Finset.mem_filter.mp hk).1
  have hw := (manuscriptRows_attachment_gates hN he he8 ht).2.2
  have hcop := P5CausalRhoQuotientBridge.moduli_coprime_multiplier (policy m.1) N
    (Nat.ceil (cutoff N)) (m.1.1 * m.1.2) _ _ hw
    (P5CausalRhoQuotientBridge.row_multiplier_rough ht') hk'
  exact ⟨(Nat.squarefree_mul hcop).mpr
    ⟨chenY6PrimeSelector_multiplier_squarefree ht',
      actualLowerSmallRoughModuli_squarefree _ _ _ _ _ hk'⟩,
    Nat.coprime_mul_iff_left.mpr ⟨(chenY6PrimeSelector_sieve_data ht').2.1,
      actualLowerSmallRoughModuli_coprime_target _ _ _ _ _ hk'⟩⟩

/-- Exact regrouping for any test of the full physical modulus. -/
theorem manuscriptModulusCoefficient_fubini (N : ℕ) (precision : ℝ) (E : ℕ × ℕ → Prop)
    (policy : (ℕ × ℕ) → List ℕ → Bool) (F : ℕ → ℝ) :
    ∑ q ∈ manuscriptModuli N precision E policy, manuscriptModulusCoefficient N precision E policy q * F q =
      ∑ m ∈ manuscriptMarks N precision E policy, manuscriptMarkCoefficient N precision policy m * F (manuscriptModulus m) := by
  rw [← Finset.sum_fiberwise_of_maps_to
    (s := manuscriptMarks N precision E policy) (t := manuscriptModuli N precision E policy)
    (g := manuscriptModulus) (fun _ hm => Finset.mem_image_of_mem manuscriptModulus hm)
    (fun m => manuscriptMarkCoefficient N precision policy m * F (manuscriptModulus m))]
  apply Finset.sum_congr rfl
  intro q _
  unfold manuscriptModulusCoefficient
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro m hm
  rw [(Finset.mem_filter.mp hm).2]

/-- The singleton primitive test uses the original sharp prefix and the
same attached lower coefficient as the physical sixth count. -/
theorem manuscriptSignedPrimeSum_eq_modulus_sum (N : ℕ) (precision : ℝ) (E : ℕ × ℕ → Prop)
    (policy : (ℕ × ℕ) → List ℕ → Bool) :
    manuscriptSignedPrimeSum N precision E policy =
      ∑ q ∈ manuscriptModuli N precision E policy, manuscriptModulusCoefficient N precision E policy q *
        finitePrimitiveDiscrepancy (chenPrimePrefix N) (fun _ => 1) N q := by
  rw [manuscriptModulusCoefficient_fubini, manuscriptMarks, Finset.sum_sigma]
  rfl

end
end ImbalancedChen.P5U6CausalLevelGeometry
