import ImbalancedChen.P3BMarkedModulusCollision
import ImbalancedChen.P3BMarkedWholeBoxTensor
import ImbalancedChen.Part3ProperPowerLogSaving
import Batteries.Tactic.OpenPrivate

/-!
# Squarefree payment in the literal marked medium discrepancy

Frozen 1106, `coef:collision` and the medium branch of
`coef:prime-product-insertion`. The product fibres of the actual medium
source and its three one-bounded modulus factors are bounded by divisor
powers. The squarefree restriction can therefore be removed on the exact
`MediumAtom` signed error, including the complete-product diagonal and the
same primitive coprime mean. All support conditions concern active terms.
-/

namespace ImbalancedChen.Part3.MarkedMediumSquarefreeReturn

open Classical Filter Finset
open scoped BigOperators Topology

noncomputable section

open private divisor_power_subpower from ImbalancedChen.Part3ProperPowerLogSaving
open private marked_sum_eq_modulus_fibres from ImbalancedChen.P3BMarkedModulusCollision
open private groupSupport_rough from ImbalancedChen.P3BMarkedWholeBoxTensor
open MarkedWholeBoxTensor

private theorem norm_fibre_le {ι : Type*} (S : Finset ι) (p : ι → ℕ) (v : ι → ℂ)
    (n K : ℕ) {M : ℝ} (hM : 0 ≤ M) (hK : (S.filter (fun i => p i = n)).card ≤ K)
    (hv : ∀ i ∈ S, p i = n → ‖v i‖ ≤ M) :
    ‖finiteProductMass S p v n‖ ≤ (K : ℝ) * M := by
  rw [finiteProductMass, ← sum_filter]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ S.filter (fun i => p i = n), M := by
      apply sum_le_sum
      intro i hi
      exact hv i (mem_filter.mp hi).1 (mem_filter.mp hi).2
    _ = ((S.filter (fun i => p i = n)).card : ℝ) * M := by
      simp only [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hK) hM

private def sourceMass (d : MediumAtom) : ℕ → ℂ :=
  finiteProductMass (d.alphaCarrier ×ˢ d.betaCarrier) (fun p => p.1 * p.2)
    (fun p => d.alpha p.1 * d.beta p.2)

private theorem norm_sourceMass_le (d : MediumAtom) (B : ℕ)
    (hα : ∀ a ∈ d.alphaCarrier, ‖d.alpha a‖ ≤ 1)
    (hβ : ∀ b ∈ d.betaCarrier, ‖d.beta b‖ ≤ (b.divisors.card : ℝ) ^ B)
    {n : ℕ} (hn : 0 < n) : ‖sourceMass d n‖ ≤ (n.divisors.card : ℝ) ^ (B + 1) := by
  let S := d.alphaCarrier ×ˢ d.betaCarrier
  let T := S.filter (fun p => p.1 * p.2 = n)
  have hc : T.card ≤ n.divisors.card := by
    apply card_le_card_of_injOn Prod.fst
    · intro p hp
      exact Nat.mem_divisors.mpr ⟨⟨p.2, (mem_filter.mp hp).2.symm⟩, hn.ne'⟩
    · intro p hp q hq hfirst
      have hpp := (mem_filter.mp hp).2
      have hqq := (mem_filter.mp hq).2
      have hp1 : p.1 ≠ 0 := by
        intro hz
        rw [hz, zero_mul] at hpp
        exact hn.ne' hpp.symm
      exact Prod.ext hfirst (mul_left_cancel₀ hp1 (by rw [hpp, hfirst, hqq]))
  have hb (p : ℕ × ℕ) (hp : p ∈ S) (hpn : p.1 * p.2 = n) :
      ‖d.alpha p.1 * d.beta p.2‖ ≤ (n.divisors.card : ℝ) ^ B := by
    have hdvd : p.2 ∣ n := by rw [← hpn]; exact dvd_mul_left _ _
    have hle := SignedModulusPayment.card_divisors_le_of_dvd hn.ne' hdvd
    rw [norm_mul]
    refine (mul_le_mul (hα p.1 (mem_product.mp hp).1) (hβ p.2 (mem_product.mp hp).2)
      (norm_nonneg _) zero_le_one).trans ?_
    rw [one_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hle) _
  unfold sourceMass
  exact (norm_fibre_le S _ _ n n.divisors.card (by positivity) hc hb).trans_eq
    (by ring)

private abbrev ModulusTriple := ℕ × (ℕ × ℕ)

private def modulus (p : ModulusTriple) : ℕ := p.1 * p.2.1 * p.2.2

private def modulusWeight (d : MediumAtom) (p : ModulusTriple) : ℂ :=
  d.gamma1 p.1 * d.gamma2 p.2.1 * d.gamma3 p.2.2

private def activeTriples (d : MediumAtom) : Finset ModulusTriple :=
  (factorCarrier d.Q1 ×ˢ (factorCarrier d.Q2 ×ˢ factorCarrier d.Q3)).filter
    (fun p => modulusWeight d p ≠ 0)

private theorem norm_modulus_fibre_le (d : MediumAtom)
    (hγ1 : ∀ q ∈ factorCarrier d.Q1, ‖d.gamma1 q‖ ≤ 1)
    (hγ2 : ∀ q ∈ factorCarrier d.Q2, ‖d.gamma2 q‖ ≤ 1)
    (hγ3 : ∀ q ∈ factorCarrier d.Q3, ‖d.gamma3 q‖ ≤ 1)
    {n : ℕ} (hn : 0 < n) :
    ‖finiteProductMass (activeTriples d) modulus (modulusWeight d) n‖ ≤
      (n.divisors.card : ℝ) ^ 2 := by
  let T := (activeTriples d).filter (fun p => modulus p = n)
  have hc : T.card ≤ n.divisors.card ^ 2 := by
    rw [pow_two, ← card_product]
    apply card_le_card_of_injOn (fun p : ModulusTriple => (p.1, p.2.1))
    · intro p hp
      have he : modulus p = n := (mem_filter.mp hp).2
      simp only [modulus] at he
      apply mem_product.mpr
      constructor
      · exact Nat.mem_divisors.mpr ⟨⟨p.2.1 * p.2.2, by rw [← he, Nat.mul_assoc]⟩, hn.ne'⟩
      · exact Nat.mem_divisors.mpr ⟨⟨p.1 * p.2.2, by rw [← he, Nat.mul_assoc, mul_left_comm]⟩, hn.ne'⟩
    · intro p hp q hq he
      have hpp : modulus p = n := (mem_filter.mp hp).2
      have hqq : modulus q = n := (mem_filter.mp hq).2
      have h1 := congrArg Prod.fst he
      have h2 := congrArg Prod.snd he
      change p.1 = q.1 at h1
      change p.2.1 = q.2.1 at h2
      have hn0 : p.1 * p.2.1 ≠ 0 := by
        intro hz
        simp only [modulus, hz, zero_mul] at hpp
        exact hn.ne' hpp.symm
      refine Prod.ext h1 (Prod.ext h2 (mul_left_cancel₀ hn0 ?_))
      rw [h1, h2, ← modulus, hqq, ← hpp, modulus, h1, h2]
  have hwt (p : ModulusTriple) (hp : p ∈ activeTriples d) : ‖modulusWeight d p‖ ≤ 1 := by
    obtain ⟨h1, h23⟩ := mem_product.mp (mem_filter.mp hp).1
    obtain ⟨h2, h3⟩ := mem_product.mp h23
    simp only [modulusWeight, norm_mul]
    have h12 := (mul_le_mul (hγ1 _ h1) (hγ2 _ h2) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    exact (mul_le_mul h12 (hγ3 _ h3) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  simpa only [mul_one, Nat.cast_pow] using
    norm_fibre_le (activeTriples d) modulus (modulusWeight d) n (n.divisors.card ^ 2)
      zero_le_one hc (fun p hp _ => hwt p hp)

private theorem discrepancy_eq_sourceMass (d : MediumAtom) (N Y q : ℕ)
    (hN : d.residue = (N : ℤ))
    (hs : ∀ n ∈ d.alphaCarrier, ∀ m ∈ d.betaCarrier,
      d.alpha n * d.beta m ≠ 0 → n * m ∈ Icc 1 Y) :
    (∑ b ∈ Icc 1 Y, sourceMass d b * finiteProductKernel q N b) = d.discrepancy q := by
  have hf := finiteProductSignedError_fibres (d.alphaCarrier ×ˢ d.betaCarrier)
    (fun p => p.1 * p.2) (fun p => d.alpha p.1 * d.beta p.2)
    (Icc 1 Y) {q} N (fun _ => 1)
    (fun p hp hn => hs p.1 (mem_product.mp hp).1 p.2 (mem_product.mp hp).2 hn)
  simp only [finiteProductSignedError, sum_singleton, one_mul, sum_product] at hf
  rw [sourceMass]
  refine hf.trans ?_
  unfold MediumAtom.discrepancy
  rw [hN]
  apply sum_congr rfl
  intro n _
  apply sum_congr rfl
  intro m _
  have hm :
      (((n * m : ℕ) : ℤ) % (q : ℤ) = (N : ℤ) % (q : ℤ)) ↔ n * m ≡ N [MOD q] :=
    Int.natCast_modEq_iff
  simp only [finiteProductKernel, hm]

/-- The physical version of the literal medium atom retains squarefreeness
on the product of its three moduli. -/
def squarefreeSignedError (d : MediumAtom) : ℂ :=
  ∑ q1 ∈ factorCarrier d.Q1, ∑ q2 ∈ factorCarrier d.Q2,
    ∑ q3 ∈ factorCarrier d.Q3, if Squarefree (q1 * q2 * q3)
      then d.gamma1 q1 * d.gamma2 q2 * d.gamma3 q3 * d.discrepancy (q1 * q2 * q3) else 0

private theorem sum_active_eq (d : MediumAtom) (keep : ℕ → Prop)
    [DecidablePred keep] :
    (∑ t ∈ activeTriples d with keep (modulus t), modulusWeight d t * d.discrepancy (modulus t)) =
      ∑ q1 ∈ factorCarrier d.Q1, ∑ q2 ∈ factorCarrier d.Q2, ∑ q3 ∈ factorCarrier d.Q3,
        if keep (q1 * q2 * q3) then
          d.gamma1 q1 * d.gamma2 q2 * d.gamma3 q3 * d.discrepancy (q1 * q2 * q3) else 0 := by
  rw [activeTriples, filter_filter]
  simp only [sum_filter, sum_product]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro c _
  by_cases h : d.gamma1 a * d.gamma2 b * d.gamma3 c = 0 <;>
    simp [modulus, modulusWeight, h]


/-- Uniform compatibility of the physical squarefree modulus restriction with
the literal F041 medium atom. Both product-fibre envelopes are derived
from the displayed coefficient bounds and the complete source and modulus
supports. The threshold precedes the medium atom and its moving residue. -/
theorem eventually_squarefree_sub_medium_log_saving (A B : ℕ) {ω C : ℝ}
    (hω : 0 < ω) (hC : 0 < C) :
    ∀ᶠ N : ℕ in atTop, ∀ (d : MediumAtom) (Y : ℕ),
      d.residue = (N : ℤ) → (Y : ℝ) ≤ C * N →
      (∀ n ∈ d.alphaCarrier, ‖d.alpha n‖ ≤ 1) →
      (∀ m ∈ d.betaCarrier, ‖d.beta m‖ ≤ (m.divisors.card : ℝ) ^ B) →
      (∀ q ∈ factorCarrier d.Q1, ‖d.gamma1 q‖ ≤ 1) →
      (∀ q ∈ factorCarrier d.Q2, ‖d.gamma2 q‖ ≤ 1) →
      (∀ q ∈ factorCarrier d.Q3, ‖d.gamma3 q‖ ≤ 1) →
      (∀ n ∈ d.alphaCarrier, ∀ m ∈ d.betaCarrier,
        d.alpha n * d.beta m ≠ 0 → n * m ∈ Icc 1 Y) →
      (∀ a ∈ factorCarrier d.Q1, ∀ b ∈ factorCarrier d.Q2, ∀ c ∈ factorCarrier d.Q3,
        d.gamma1 a * d.gamma2 b * d.gamma3 c ≠ 0 →
        a * b * c ∈ Icc 1 N ∧ ∃ e r : ℕ, a * b * c = e * r ∧ Squarefree e ∧
          ∀ p : ℕ, p.Prime → p ∣ r → (N : ℝ) ^ ω ≤ (p : ℝ)) →
      ‖d.signedError - squarefreeSignedError d‖ ≤ (N : ℝ) / Real.log (N : ℝ) ^ A := by
  have hδ : 0 < ω / 4 := by positivity
  obtain ⟨Tρ, hTρ, hbρ⟩ := divisor_power_subpower 2 hδ
  obtain ⟨Tc, hTc, hbc⟩ := divisor_power_subpower (B + 1) hδ
  let Cc := Tc * C ^ (ω / 4)
  have hCc : 0 ≤ Cc := by dsimp only [Cc]; positivity
  filter_upwards [MarkedModulusCollision.eventually_norm_signedError_sub_squarefree_log_saving
    (C := C) A hω hTρ.le hCc] with N hpay
  intro d Y ha hY hα hβ hγ1 hγ2 hγ3 hs hmod
  let S := activeTriples d
  let Q := S.image modulus
  let ρ := finiteProductMass S modulus (modulusWeight d)
  have hdata (p : ModulusTriple) (hp : p ∈ S) :
      modulus p ∈ Icc 1 N ∧ ∃ e r : ℕ, modulus p = e * r ∧ Squarefree e ∧
        ∀ l : ℕ, l.Prime → l ∣ r → (N : ℝ) ^ ω ≤ (l : ℝ) := by
    obtain ⟨hm, hv⟩ := mem_filter.mp hp
    obtain ⟨ha, hbc⟩ := mem_product.mp hm
    obtain ⟨hb, hc⟩ := mem_product.mp hbc
    exact hmod p.1 ha p.2.1 hb p.2.2 hc hv
  have hQ : Q ⊆ Icc 1 N := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
    exact (hdata p hp).1
  have hρ (q : ℕ) (hq : q ∈ Q) : ‖ρ q‖ ≤ Tρ * (N : ℝ) ^ (ω / 4) := by
    obtain ⟨hq1, hqN⟩ := mem_Icc.mp (hQ hq)
    have hq0 : 0 < q := hq1
    exact (norm_modulus_fibre_le d hγ1 hγ2 hγ3 hq0).trans
      ((hbρ q hq0).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hqN) hδ.le) hTρ.le))
  have hc (b : ℕ) (hb : b ∈ Icc 1 Y) : ‖sourceMass d b‖ ≤ Cc * (N : ℝ) ^ (ω / 4) := by
    obtain ⟨hb1, hbY⟩ := mem_Icc.mp hb
    have hb0 : 0 < b := hb1
    have hle : (b : ℝ) ≤ C * N := (Nat.cast_le.mpr hbY).trans hY
    calc
      _ ≤ (b.divisors.card : ℝ) ^ (B + 1) := norm_sourceMass_le d B hα hβ hb0
      _ ≤ Tc * (b : ℝ) ^ (ω / 4) := hbc b hb0
      _ ≤ Tc * (C * N) ^ (ω / 4) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) hle hδ.le) hTc.le
      _ = _ := by rw [Real.mul_rpow hC.le (Nat.cast_nonneg N), mul_assoc]
  have hsplit (q : ℕ) (hq : q ∈ Q) (_ : ρ q ≠ 0) :
      ∃ e r : ℕ, q = e * r ∧ Squarefree e ∧
        ∀ l : ℕ, l.Prime → l ∣ r → (N : ℝ) ^ ω ≤ (l : ℝ) := by
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
    exact (hdata p hp).2
  have hall : finiteProductSignedError (Icc 1 Y) Q N ρ (sourceMass d) = d.signedError := by
    unfold finiteProductSignedError
    simp_rw [discrepancy_eq_sourceMass d N Y _ ha hs]
    have hf := marked_sum_eq_modulus_fibres S modulus (modulusWeight d) d.discrepancy (fun _ => True)
    simp only [filter_true] at hf
    rw [← hf]
    simpa only [filter_true, if_true, MediumAtom.signedError] using sum_active_eq d (fun _ => True)
  have hsf : finiteProductSignedError (Icc 1 Y) (Q.filter Squarefree) N ρ (sourceMass d) =
      squarefreeSignedError d := by
    unfold finiteProductSignedError
    simp_rw [discrepancy_eq_sourceMass d N Y _ ha hs]
    rw [← marked_sum_eq_modulus_fibres S modulus (modulusWeight d) d.discrepancy Squarefree]
    exact sum_active_eq d Squarefree
  rw [← hall, ← hsf]
  exact hpay Y N N Q ρ (sourceMass d) hY le_rfl hQ hc hρ hsplit


/-- The exact grouped coefficients of `four_marked_physical_row_tensor`
on the medium atom's three bands. Its residue, interval and arithmetic
source weights remain those of the given atom. -/
def wholeBoxMedium {ι : Type*} (d : MediumAtom) (P : ι → Finset ℕ) (W : ℕ → ℝ)
    (s₁ s₂ s₃ : List ι) (N cap rank : ℕ) (w L : ℝ) : MediumAtom :=
  { d with
    gamma1 := fun q => (groupCoefficient P W s₁ q : ℂ)
    gamma2 := fun q => (groupCoefficient P W s₂ q : ℂ)
    gamma3 := fun q => (attachedGroupCoefficient P W s₃ N cap w L rank q : ℂ) }

private theorem groupCoefficient_mem_support_of_ne_zero {ι : Type*} (P : ι → Finset ℕ)
    (W : ℕ → ℝ) (s : List ι) {q : ℕ} (hq : groupCoefficient P W s q ≠ 0) :
    q ∈ groupSupport P s := by
  by_contra h
  have hz : ((actualPrimeSlotBox P s).filter (fun ps => ps.prod = q)) = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun ps hps =>
      h (mem_image.mpr ⟨ps, (mem_filter.mp hps).1, (mem_filter.mp hps).2⟩)
  exact hq (by
    simp only [groupCoefficient, actualNormalizedPrimeTupleCoefficient, actualPrimeTupleCoefficient,
      hz, card_empty, Nat.cast_zero, zero_div, zero_mul])

/-- Same-coefficient squarefree payment for the actual three marked-box
factors. The rough-square witness comes from the prime alphabets and the
literal small Rosser support. No envelope on modulus fibres or source
fibres is a premise. -/
theorem eventually_marked_box_squarefree_medium_log_saving {ι : Type*}
    (A B : ℕ) {ω C : ℝ} (hω : 0 < ω) (hC : 0 < C) :
    ∀ᶠ N : ℕ in atTop, ∀ (d : MediumAtom) (Y cap rank : ℕ) (L : ℝ)
      (P : ι → Finset ℕ) (W : ℕ → ℝ) (s₁ s₂ s₃ : List ι),
      let w := (N : ℝ) ^ ω
      let box := wholeBoxMedium d P W s₁ s₂ s₃ N cap rank w L
      d.residue = (N : ℤ) → (Y : ℝ) ≤ C * N →
      (∀ n ∈ d.alphaCarrier, ‖d.alpha n‖ ≤ 1) →
      (∀ m ∈ d.betaCarrier, ‖d.beta m‖ ≤ (m.divisors.card : ℝ) ^ B) →
      (∀ n ∈ d.alphaCarrier, ∀ m ∈ d.betaCarrier,
        d.alpha n * d.beta m ≠ 0 → n * m ∈ Icc 1 Y) →
      (∀ i ∈ s₁, ∀ p ∈ P i, p.Prime ∧ w ≤ (p : ℝ)) →
      (∀ i ∈ s₂, ∀ p ∈ P i, p.Prime ∧ w ≤ (p : ℝ)) →
      (∀ i ∈ s₃, ∀ p ∈ P i, p.Prime ∧ w ≤ (p : ℝ)) →
      (∀ p, p.Prime → |W p| ≤ 1) →
      (∀ a ∈ factorCarrier d.Q1, ∀ b ∈ factorCarrier d.Q2, ∀ c ∈ factorCarrier d.Q3,
        box.gamma1 a * box.gamma2 b * box.gamma3 c ≠ 0 → a * b * c ≤ N) →
      ‖box.signedError - squarefreeSignedError box‖ ≤ (N : ℝ) / Real.log (N : ℝ) ^ A := by
  filter_upwards [eventually_squarefree_sub_medium_log_saving A B hω hC] with N hN
  intro d Y cap rank L P W s₁ s₂ s₃ w box hres hY hα hβ hs h₁ h₂ h₃ hW hcap
  have hb₁ (a : ℕ) (_ : a ∈ factorCarrier d.Q1) : ‖box.gamma1 a‖ ≤ 1 := by
    change ‖(groupCoefficient P W s₁ a : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_groupCoefficient_le_one P W s₁ (fun i hi p hp => (h₁ i hi p hp).1) hW a
  have hb₂ (b : ℕ) (_ : b ∈ factorCarrier d.Q2) : ‖box.gamma2 b‖ ≤ 1 := by
    change ‖(groupCoefficient P W s₂ b : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_groupCoefficient_le_one P W s₂ (fun i hi p hp => (h₂ i hi p hp).1) hW b
  have hb₃ (c : ℕ) (_ : c ∈ factorCarrier d.Q3) : ‖box.gamma3 c‖ ≤ 1 := by
    change ‖(attachedGroupCoefficient P W s₃ N cap w L rank c : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_attachedGroupCoefficient_le_one P W s₃ N cap w L rank h₃ hW c
  refine hN box Y hres hY hα hβ hb₁ hb₂ hb₃ hs ?_
  intro a ha b hb c hc hn
  have hn₁ : groupCoefficient P W s₁ a ≠ 0 := by
    intro hz
    exact hn (by simp [box, wholeBoxMedium, hz])
  have hn₂ : groupCoefficient P W s₂ b ≠ 0 := by
    intro hz
    exact hn (by simp [box, wholeBoxMedium, hz])
  have hn₃ : attachedGroupCoefficient P W s₃ N cap w L rank c ≠ 0 := by
    intro hz
    exact hn (by simp [box, wholeBoxMedium, hz])
  have hca : RoughPrimeSupportedAt w a :=
    groupSupport_rough P s₁ h₁ (groupCoefficient_mem_support_of_ne_zero P W s₁ hn₁)
  have hcb : RoughPrimeSupportedAt w b :=
    groupSupport_rough P s₂ h₂ (groupCoefficient_mem_support_of_ne_zero P W s₂ hn₂)
  have hcc : c ∈ attachedGroupSupport P s₃ N cap w := by
    by_contra h
    exact hn₃ (smallRoughRho_eq_zero_of_not_mem _ _ _ _ _ h)
  have hle := hcap a ha b hb c hc hn
  obtain ⟨⟨e, r⟩, heR, rfl⟩ := mem_image.mp hcc
  obtain ⟨he, hr⟩ := mem_product.mp heR
  have hce := actualSmallRosserSupport_squarefree N cap w he
  have hcr : RoughPrimeSupportedAt w r := groupSupport_rough P s₃ h₃ hr
  have hprod : 0 < a * b * (e * r) :=
    Nat.mul_pos (Nat.mul_pos (Nat.pos_of_ne_zero hca.1) (Nat.pos_of_ne_zero hcb.1))
      (Nat.mul_pos (Nat.pos_of_ne_zero hce.ne_zero) (Nat.pos_of_ne_zero hcr.1))
  refine ⟨mem_Icc.mpr ⟨hprod, hle⟩, e, a * b * r, by ac_rfl, hce, ?_⟩
  intro p hp hdiv
  rcases hp.dvd_mul.mp hdiv with hab | hr
  · rcases hp.dvd_mul.mp hab with ha | hb
    · exact hca.2 p (hp.mem_primeFactors ha hca.1)
    · exact hcb.2 p (hp.mem_primeFactors hb hcb.1)
  · exact hcr.2 p (hp.mem_primeFactors hr hcr.1)

end
end ImbalancedChen.Part3.MarkedMediumSquarefreeReturn
