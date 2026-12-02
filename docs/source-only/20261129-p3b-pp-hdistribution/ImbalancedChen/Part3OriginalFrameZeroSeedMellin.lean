import ImbalancedChen.Part3NativeCuspCompactMellinSynthesis
import ImbalancedChen.Part3ActualFrameZeroSeedMellinResidue
import ImbalancedChen.Part3ActualNativeCuspRowClasses
import Batteries.Tactic.OpenPrivate

/-! The exact sharp-strip representatives of the original arbitrary-frame
zero-mode trace. Each effective representative has exactly two signed rows. -/
namespace ImbalancedChen.Part3.OriginalFrameZeroSeedMellin20261027

noncomputable section
open Set Complex Matrix Matrix.SpecialLinearGroup UpperHalfPlane
open scoped MatrixGroups UpperHalfPlane
open PrimitiveEisensteinParameterAnalytic NativeAllCuspEisenstein20261026b
open ActualCharacterCuspExpansion20261110
open Gamma0ParabolicBottomRow20261025a Gamma0GeneralCuspWidth20261025a
open Gamma0GeneralCuspUnitPeriod20261025a GammaInfinityTranslationStrip20261025a
open Gamma0EffectiveActionKernel20261024z Gamma0EffectiveFiniteUnfolding20261025a
open Gamma0CarrierAESection20261025a Gamma0CarrierMeasurableInverse20261025a
open Gamma0ComplexL1PoincareUnfolding20261025a Gamma0QuotientConullTransport20261025a
open NativeCuspCompactMellinSynthesis20261027 ActualIncompleteEisensteinTransform20261110
open CompactCuspParabolicL220261025a NormalizedCuspCompactPoincare20261026b
open ActualInfinityKloostermanSeed20261025a
open SmoothZeroHeightSeedProfiles20261026b CompactHeightMellinInversion20261027
open private rowHeight from ImbalancedChen.Part3NativeCuspCompactMellinSynthesis

private def deck (N : ℕ) (hN : 0 < N) (g : SL(2, ℤ)) (k : ℤ) :
    CongruenceSubgroup.Gamma0 N :=
  ⟨g * ModularGroup.T ^ ((cuspWidth N g : ℤ) * k) * g⁻¹, width_multiple_mem_gamma0 N hN g k⟩

private def chart (N : ℕ) (hN : 0 < N) (g : SL(2, ℤ))
    (a : CongruenceSubgroup.Gamma0 N) (z : ℍ) : ℍ :=
  (normalizedScaling N hN g)⁻¹ • ((a : SL(2, ℤ)) • z)

private theorem chart_deck (N : ℕ) (hN : 0 < N) (g : SL(2, ℤ))
    (a : CongruenceSubgroup.Gamma0 N) (k : ℤ) (z : ℍ) :
    chart N hN g (deck N hN g k * a) z = (k : ℝ) +ᵥ chart N hN g a z := by
  let S := normalizedScaling N hN g
  let u := chart N hN g a z
  have ha : S • u = (a : SL(2, ℤ)) • z := smul_inv_smul _ _
  change S⁻¹ • (((deck N hN g k : SL(2, ℤ)) * (a : SL(2, ℤ))) • z) = _
  rw [mul_smul, ← ha]
  change (normalizedScaling N hN g)⁻¹ •
    ((g * ModularGroup.T ^ ((cuspWidth N g : ℤ) * k) * g⁻¹) • (normalizedScaling N hN g • u)) = _
  rw [normalizedScaling_deck_action N hN g k u, inv_smul_smul, UpperHalfPlane.modular_T_zpow_smul]

private theorem oriented_deck (N : ℕ) (hN : 0 < N) (g : SL(2, ℤ))
    (a b : CongruenceSubgroup.Gamma0 N)
    (hr : bottomRow (g⁻¹ * (a : SL(2, ℤ))) = bottomRow (g⁻¹ * (b : SL(2, ℤ)))) :
    ∃ k : ℤ, a = deck N hN g k * b := by
  obtain ⟨j, hj⟩ := (bottomRow_eq_iff_left_translation (g⁻¹ * (b : SL(2, ℤ)))
    (g⁻¹ * (a : SL(2, ℤ)))).mp hr
  have e : (a : SL(2, ℤ)) * (b : SL(2, ℤ))⁻¹ = g * ModularGroup.T ^ j * g⁻¹ := by
    calc
      _ = g * (g⁻¹ * (a : SL(2, ℤ))) * (b : SL(2, ℤ))⁻¹ := by group
      _ = _ := by rw [hj]; group
  have hm : g * ModularGroup.T ^ j * g⁻¹ ∈ CongruenceSubgroup.Gamma0 N :=
    e ▸ (a * b⁻¹).property
  obtain ⟨k, hk⟩ := (conjugated_translation_mem_iff_multiple N hN g j).mp hm
  refine ⟨k, Subtype.ext ?_⟩
  change (a : SL(2, ℤ)) = (g * ModularGroup.T ^ ((cuspWidth N g : ℤ) * k) * g⁻¹) * (b : SL(2, ℤ))
  rw [← hk, ← e]
  group

private theorem oriented_eq_on_strip (N : ℕ) (hN : 0 < N) (g : SL(2, ℤ)) (z : ℍ)
    (a b : CongruenceSubgroup.Gamma0 N) (ha : chart N hN g a z ∈ strip) (hb : chart N hN g b z ∈ strip)
    (hr : bottomRow (g⁻¹ * (a : SL(2, ℤ))) = bottomRow (g⁻¹ * (b : SL(2, ℤ)))) : a = b := by
  obtain ⟨k, hk⟩ := oriented_deck N hN g a b hr
  have e : (chart N hN g a z).re = (k : ℝ) + (chart N hN g b z).re := by
    rw [hk, chart_deck, UpperHalfPlane.vadd_re]
  have k_lo : (-1 : ℝ) < (k : ℝ) := by linarith [ha.1, hb.2]
  have k_hi : (k : ℝ) < 1 := by linarith [ha.2, hb.1]
  have klo : (-1 : ℤ) < k := by exact_mod_cast k_lo
  have khi : k < 1 := by exact_mod_cast k_hi
  have hz : k = 0 := by omega
  have hd : deck N hN g 0 = 1 := Subtype.ext (by simp [deck])
  simpa only [hz, hd, one_mul] using hk

private def flip (N : ℕ) (a : CongruenceSubgroup.Gamma0 N) : CongruenceSubgroup.Gamma0 N :=
  gamma0NegOne N * a

@[simp] private theorem flip_coe (N : ℕ) (a : CongruenceSubgroup.Gamma0 N) :
    (flip N a : SL(2, ℤ)) = -(a : SL(2, ℤ)) := by
  change (-1 : SL(2, ℤ)) * (a : SL(2, ℤ)) = _
  simp

@[simp] private theorem flip_flip (N : ℕ) (a : CongruenceSubgroup.Gamma0 N) :
    flip N (flip N a) = a := Subtype.ext (by simp)

private theorem ne_flip (N : ℕ) (a : CongruenceSubgroup.Gamma0 N) : a ≠ flip N a := by
  intro e
  have hcoe : (a : SL(2, ℤ)) = -(a : SL(2, ℤ)) := by simpa using congrArg Subtype.val e
  have h10 := congrArg (fun m : SL(2, ℤ) => m 1 0) hcoe
  have h11 := congrArg (fun m : SL(2, ℤ) => m 1 1) hcoe
  simp only [coe_neg, Matrix.neg_apply] at h10 h11
  have hc : (a : SL(2, ℤ)) 1 0 = 0 := by omega
  have hd : (a : SL(2, ℤ)) 1 1 = 0 := by omega
  have hdet := (a : SL(2, ℤ)).det_coe
  rw [Matrix.det_fin_two, hc, hd, mul_zero, mul_zero, sub_zero] at hdet
  exact zero_ne_one hdet

private theorem mk_flip (N : ℕ) (a : CongruenceSubgroup.Gamma0 N) :
    (QuotientGroup.mk (flip N a) : effectiveGamma0 N) = QuotientGroup.mk a := by
  rw [flip, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).2 (gamma0NegOne_mem_kernel N), one_mul]

private theorem eq_or_flip_of_mk_eq (N : ℕ) (a b : CongruenceSubgroup.Gamma0 N)
    (he : (QuotientGroup.mk a : effectiveGamma0 N) = QuotientGroup.mk b) : a = b ∨ a = flip N b := by
  have hb : a * b⁻¹ ∈ gamma0ActionKernel N := by
    apply (QuotientGroup.eq_one_iff _).1
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, he, mul_inv_cancel]
  have eq : (a : SL(2, ℤ)) = ((a * b⁻¹ : CongruenceSubgroup.Gamma0 N) : SL(2, ℤ)) * (b : SL(2, ℤ)) := by
    change (a : SL(2, ℤ)) = ((a : SL(2, ℤ)) * (b : SL(2, ℤ))⁻¹) * (b : SL(2, ℤ))
    group
  rcases (gamma0_actionKernel_iff N (a * b⁻¹)).mp hb with h | h
  · exact Or.inl (Subtype.ext (by simpa only [h, one_mul] using eq))
  · exact Or.inr (Subtype.ext (by simpa [h] using eq))

private def chooseSign (N : ℕ) (a : CongruenceSubgroup.Gamma0 N) (sign : Bool) :
    CongruenceSubgroup.Gamma0 N := if sign then flip N a else a

private theorem mk_chooseSign (N : ℕ) (a : CongruenceSubgroup.Gamma0 N) (sign : Bool) :
    (QuotientGroup.mk (chooseSign N a sign) : effectiveGamma0 N) = QuotientGroup.mk a := by
  cases sign <;> simp [chooseSign, mk_flip]

private theorem chart_chooseSign (N : ℕ) (hN : 0 < N) (g : SL(2, ℤ))
    (a : CongruenceSubgroup.Gamma0 N) (sign : Bool) (z : ℍ) :
    chart N hN g (chooseSign N a sign) z = chart N hN g a z := by
  unfold chart
  exact congrArg ((normalizedScaling N hN g)⁻¹ • ·) (same_effective_class_action N _ _ (mk_chooseSign N a sign) z)

private abbrev Active (N : ℕ) (hN : 0 < N) (g : SL(2, ℤ)) (z : ℍ) :=
  {a : effectiveGamma0 N // chart N hN g (effectiveRepresentative N a) z ∈ strip}

private def allowedPairOf (N : ℕ) (g : SL(2, ℤ)) (a : CongruenceSubgroup.Gamma0 N) : AllowedPair N g :=
  ⟨matrixRow (g⁻¹ * (a : SL(2, ℤ))), ⟨a, rfl⟩⟩

private def stripPair (N : ℕ) (hN : 0 < N) (g : SL(2, ℤ)) (z : ℍ) (a : Active N hN g z × Bool) :
    AllowedPair N g := allowedPairOf N g (chooseSign N (effectiveRepresentative N a.1.1) a.2)

private theorem stripPair_bijective (N : ℕ) (hN : 0 < N) (g : SL(2, ℤ)) (z : ℍ) :
    Function.Bijective (stripPair N hN g z) := by
  constructor
  · rintro ⟨a, i⟩ ⟨b, j⟩ hr
    let A := effectiveRepresentative N a.1
    let B := effectiveRepresentative N b.1
    have he : chooseSign N A i = chooseSign N B j := by
      apply oriented_eq_on_strip N hN g z
      · simpa only [chart_chooseSign] using a.2
      · simpa only [chart_chooseSign] using b.2
      · exact congrArg (fun r : AllowedPair N g => r.1.1) hr
    have hab : a = b := Subtype.ext (by
      have h := congrArg (fun w : CongruenceSubgroup.Gamma0 N => (QuotientGroup.mk w : effectiveGamma0 N)) he
      simpa only [mk_chooseSign, A, B, effectiveRepresentative_class] using h)
    subst b
    have hij : i = j := by
      cases i <;> cases j
      · rfl
      · exact False.elim (ne_flip N A he)
      · exact False.elim (ne_flip N A he.symm)
      · rfl
    subst j
    rfl
  · intro v
    let b := rowWitness v
    let k := -⌊(chart N hN g b z).re⌋
    let a := deck N hN g k * b
    let q : effectiveGamma0 N := QuotientGroup.mk a
    have hstrip : chart N hN g a z ∈ strip := by
      change (chart N hN g (deck N hN g k * b) z).re ∈ Ico (0 : ℝ) 1
      rw [chart_deck, UpperHalfPlane.vadd_re]
      simp only [k, Int.cast_neg]
      exact ⟨by linarith [Int.floor_le (chart N hN g b z).re],
        by linarith [Int.lt_floor_add_one (chart N hN g b z).re]⟩
    let Q : Active N hN g z := ⟨q, by
      have hact := same_effective_class_action N (effectiveRepresentative N q) a
        (effectiveRepresentative_class N q) z
      change ((effectiveRepresentative N q : SL(2, ℤ)) • z) = (a : SL(2, ℤ)) • z at hact
      change (chart N hN g (effectiveRepresentative N q) z) ∈ strip
      unfold chart at hstrip ⊢
      rw [hact]
      exact hstrip⟩
    have hv : allowedPairOf N g a = v := by
      apply Subtype.ext
      apply Subtype.ext
      change bottomRow (g⁻¹ * ((g * ModularGroup.T ^ ((cuspWidth N g : ℤ) * k) * g⁻¹) * (b : SL(2, ℤ)))) = v.1.1
      rw [show g⁻¹ * ((g * ModularGroup.T ^ ((cuspWidth N g : ℤ) * k) * g⁻¹) * (b : SL(2, ℤ))) =
        ModularGroup.T ^ ((cuspWidth N g : ℤ) * k) * (g⁻¹ * (b : SL(2, ℤ))) by group,
        bottomRow_left_translation]
      exact Classical.choose_spec v.2
    rcases eq_or_flip_of_mk_eq N (effectiveRepresentative N q) a (effectiveRepresentative_class N q) with h | h
    · refine ⟨(Q, false), ?_⟩
      change allowedPairOf N g (effectiveRepresentative N q) = v
      rw [h, hv]
    · refine ⟨(Q, true), ?_⟩
      change allowedPairOf N g (flip N (effectiveRepresentative N q)) = v
      rw [h, flip_flip, hv]

private theorem stripPair_height (N : ℕ) (hN : 0 < N) (g : SL(2, ℤ)) (z : ℍ)
    (a : Active N hN g z × Bool) : rowHeight N hN g z (stripPair N hN g z a) =
      (chart N hN g (effectiveRepresentative N a.1.1) z).im := by
  let v := stripPair N hN g z a
  let b := chooseSign N (effectiveRepresentative N a.1.1) a.2
  have hr : bottomRow (g⁻¹ * (rowWitness v : SL(2, ℤ))) = bottomRow (g⁻¹ * (b : SL(2, ℤ))) :=
    Classical.choose_spec v.2
  obtain ⟨k, hk⟩ := oriented_deck N hN g (rowWitness v) b hr
  change (chart N hN g (rowWitness v) z).im = _
  rw [hk, chart_deck, UpperHalfPlane.vadd_im, chart_chooseSign]


/-- Mellin inversion of the actual sharp Poincaré seed on the physical
carrier, with the original continued-column normalization. -/
theorem original_frame_zero_Poincare_mellin_projection (N : ℕ) [NeZero N]
    (hN : 0 < N) (g : SL(2, ℤ)) (φ : SmoothHeightSeed) (σ : ℝ) (hσ : 1 < σ)
    (z : reducedCarrier N) :
    zeroPoincare N g φ.toHeightSeed (reducedProjection N z) =
      (2 * Real.pi)⁻¹ • ∫ t : ℝ, mellinAngular φ σ t * cuspEisenstein N g (verticalParameter σ t) z := by
  classical
  let E := Equiv.ofBijective (stripPair N hN g z) (stripPair_bijective N hN g z)
  let W (v : AllowedPair N g) := φ.toFun (rowHeight N hN g z v)
  let f (q : effectiveGamma0 N) := φ.toFun (chart N hN g (effectiveRepresentative N q) z).im
  have hE (q : Active N hN g z × Bool) : W (E q) = f q.1.1 :=
    congrArg φ.toFun (stripPair_height N hN g z q)
  have h := native_signed_row_mellin N hN g φ σ hσ z
  have hs : Summable (fun q : Active N hN g z × Bool => f q.1.1) :=
    (E.summable_iff.mpr h.1).congr hE
  have hfold : (∑' v, W v) = 2 * (∑' q : Active N hN g z, f q.1) := by
    rw [← E.tsum_eq W]
    simp_rw [hE]
    rw [hs.tsum_prod, ← tsum_mul_left]
    apply tsum_congr
    intro q
    simp [tsum_fintype, two_mul]
  calc
    _ = ∑' q : Active N hN g z, f q.1 := by
      rw [zeroPoincare, complexPoincare_projection, complexSeedTrace]
      let S : Set (effectiveGamma0 N) := {q | chart N hN g (effectiveRepresentative N q) z ∈ strip}
      change (∑' q : effectiveGamma0 N, translatedSeed N (physicalFrameSeed N (NeZero.pos N) g 0 φ.toFun) q z) =
        ∑' q : S, f q.1
      rw [tsum_subtype]
      apply tsum_congr
      intro q
      change strip.indicator (fourierRadialSeed 0 φ.toFun)
        (chart N hN g (effectiveRepresentative N q) z) = S.indicator f q
      by_cases hq : q ∈ S
      · have hm : chart N hN g (effectiveRepresentative N q) z ∈ strip := hq
        rw [indicator_of_mem hq, indicator_of_mem hm]
        simp [fourierRadialSeed, f]
      · have hm : chart N hN g (effectiveRepresentative N q) z ∉ strip := hq
        rw [indicator_of_notMem hq, indicator_of_notMem hm]
    _ = (1 / 2 : ℂ) * ∑' v, W v := by rw [hfold]; ring
    _ = _ := h.2

end
end ImbalancedChen.Part3.OriginalFrameZeroSeedMellin20261027
