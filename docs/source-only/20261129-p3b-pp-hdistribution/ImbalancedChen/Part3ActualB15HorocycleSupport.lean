import ImbalancedChen.P3BM001ActualSquareE2W4B15NegativeAtomL2

/-! Compact quotient representatives of the actual B15 signed atom vectors. -/
noncomputable section
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace ImbalancedChen.Part3.ActualMarkedHorocycleSupport20261112

open Gamma0QuotientCellPushforward20261025a Gamma0EffectiveActionKernel20261024z
open Gamma0EffectiveFiniteUnfolding20261025a
open Gamma0CarrierAESection20261025a Gamma0CarrierMeasurableInverse20261025a
open Gamma0ComplexL1PoincareUnfolding20261025a Gamma0GeneralCuspUnitPeriod20261025a
open CompactCuspParabolicL220261025a NormalizedCuspCompactPoincare20261026b
open ActualContinuousPoincarePairing20261110 OriginalContinuousPoincarePackets20261110

def supportedInQuotientCompact (N : ℕ) (V : Gamma0OrbitSpace N → ℂ) : Prop :=
  ∃ K : Set ℍ, IsCompact K ∧ Function.support V ⊆ orbitProjection N '' K

private theorem periodized_support (N : ℕ) [NeZero N] (f : ℍ → ℂ) {K : Set ℍ}
    (hK : Function.support f ⊆ K) :
    Function.support (complexPoincare N f) ⊆ orbitProjection N '' K := by
  intro q hq
  by_cases H : q ∈ range (reducedProjection N)
  · obtain ⟨z,rfl⟩ := H
    rw [Function.mem_support,complexPoincare_projection] at hq
    have ex : ∃ c : effectiveGamma0 N, translatedSeed N f c z ≠ 0 := by
      by_contra e
      push Not at e
      exact hq (by simp [complexSeedTrace,e])
    obtain ⟨c,hc⟩ := ex
    exact ⟨effectiveMatrixAction N c z,hK hc,orbitProjection_smul N (effectiveRepresentative N c) z⟩
  · have hz (r : effectiveGamma0 N) : quotientSeedTerm N f r q = 0 :=
      Function.extend_apply' _ _ q H
    exact False.elim (hq (by simp [complexPoincare, hz]))

theorem marked_support (N : ℕ) [NeZero N] (one : Bool) (S : Finset ℕ) (w : ℕ → ℂ)
    (ind : ℕ → ℤ) (hn : ∀ b ∈ S,ind b ≠ 0) (ψ : ℝ → ℂ) (hψ : Continuous ψ)
    (hc : HasCompactSupport ψ) (hp : tsupport ψ ⊆ Ioi (0 : ℝ)) :
    supportedInQuotientCompact N (packet N one S w ind ψ) := by
  classical
  let g := originalFrame one
  let K := fun b => (fun z : ℍ => normalizedScaling N (NeZero.pos N) g • z) ''
    cuspSupportK (scaledSeed (ind b) ψ)
  have cK (b : ℕ) (hb : b ∈ S) : IsCompact (K b) := by
    obtain ⟨_,c,p⟩ := scaled_test (ind b) (hn b hb) ψ hψ hc hp
    exact (cuspSupportK_isCompact _ c p).image (continuous_const_smul _)
  refine ⟨⋃ b ∈ S,K b,S.finite_toSet.isCompact_biUnion (fun b hb => cK b hb),?_⟩
  intro q hq
  have ex : ∃ b ∈ S,originalPoincare N one (ind b) (scaledSeed (ind b) ψ) q ≠ 0 := by
    by_contra e
    push Not at e
    exact hq (by unfold packet; apply Finset.sum_eq_zero; intro b hb; rw [e b hb,mul_zero])
  obtain ⟨b,hb,u⟩ := ex
  obtain ⟨_,c,p⟩ := scaled_test (ind b) (hn b hb) ψ hψ hc hp
  rw [original_eq_framed N one (ind b) _ c p] at u
  have hs : Function.support (physicalFrameSeed N (NeZero.pos N) g (ind b) (scaledSeed (ind b) ψ)) ⊆ K b := by
    intro z hz
    refine ⟨(normalizedScaling N (NeZero.pos N) g)⁻¹ • z,
      cuspStripSeed_support_subset (ind b) _ hz, smul_inv_smul _ _⟩
  obtain ⟨z,hz,hq'⟩ := periodized_support N _ hs u
  exact ⟨z,mem_iUnion.mpr ⟨b,mem_iUnion.mpr ⟨hb,hz⟩⟩,hq'⟩

end ImbalancedChen.Part3.ActualMarkedHorocycleSupport20261112

namespace ImbalancedChen.Part3.M001

open CommonIntervalFourier Gamma0QuotientCellPushforward20261025a
open ActualMarkedHorocycleSupport20261112
open OriginalContinuousPoincarePackets20261110 (packet packet_L2)
open PrescribedLogTensorCoefficients20261112 (Modes)
open PrescribedLogTensorWindows20261112 (pattern rightPattern pattern_test right_test)
open P3NativePeriod64SamplingSourceOnly (D4)

local notation "phase" => P3Period64NativeReconstructionSourceOnly.e

/-- The original infinity summands give the compact representative of the
same B15 quotient vector. -/
theorem f041B15_negativeAtom_infinity_compact
    (p : F041W4Block) (X : ℝ) (j : ℕ) (l : D4 → ℤ) (z : ℕ) [NeZero z] (ξ : Modes) :
    let D : ℝ := 2 ^ p.1
    let C : ℝ := 2 ^ p.2.1
    let P : ℝ := 2 ^ j
    let I := commonBlock (f041CommonPoissonCutoff D C X) j
    let w (n : ℕ) := phase ((l 1 : ℝ) / 64 * ((n : ℝ) / P))
    let ψ := pattern ξ.1.1 ξ.2.1
    let v := packet z false I (fun n => star (w n)) (fun n => (n : ℤ)) ψ
    supportedInQuotientCompact z v ∧
      ∃ hv : MemLp v 2 (carrierPushforward z), hv.toLp v = f041B15_negativeAtom_infinityVector p X j l z ξ := by
  let D : ℝ := 2 ^ p.1
  let C : ℝ := 2 ^ p.2.1
  let P : ℝ := 2 ^ j
  let I := commonBlock (f041CommonPoissonCutoff D C X) j
  let w (n : ℕ) := phase ((l 1 : ℝ) / 64 * ((n : ℝ) / P))
  let ψ := pattern ξ.1.1 ξ.2.1
  have hn (n : ℕ) (h : n ∈ I) : (n : ℤ) ≠ 0 := by
    have hI : n ∈ Finset.Ico (2 ^ j)
        (min (2 ^ (j + 1)) (f041CommonPoissonCutoff D C X + 1)) := h
    have hpos := (pow_pos (by decide : 0 < (2 : ℕ)) j).trans_le (Finset.mem_Ico.mp hI).1
    exact_mod_cast hpos.ne'
  have hψ := pattern_test ξ.1.1 ξ.2.1
  exact ⟨marked_support z false I _ _ hn ψ hψ.1 hψ.2.1 hψ.2.2,
    packet_L2 z false I _ _ hn ψ hψ.1 hψ.2.1 hψ.2.2, rfl⟩

/-- The negative B15 cusp-one marks, including the residual phase, give
the compact representative of the same quotient vector. -/
theorem f041B15_negativeAtom_cuspOne_compact
    (a : MediumAtom) (k S : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ)
    (p₁ : ℕ × ℕ) (t₀ : ZMod (f041FourierPeriod a)) (H : ℝ)
    (p : F041W4Block) (Y Z : ℝ) (negativeU negativeM : Bool) (l : D4 → ℤ)
    (z : ℕ) [NeZero z] (ξ : Modes) :
    let T := f041SignedDyadicBetaCarrier a k S i y H p Y Z negativeU
    let β := f041ActualBeta a k S i y p₁ t₀ H p
    let h (q : F041BetaKey) := if negativeM then -(a.residue * q.1) else a.residue * q.1
    let Tz := T.filter (fun q => q.2 = z ∧ h q < 0)
    let enc : F041BetaKey ↪ ℕ := ⟨Encodable.encode, Encodable.encode_injective⟩
    let labels := Tz.map enc
    let key (r : ℕ) : F041BetaKey := (Encodable.decode r).getD (0, z)
    let b₀ (q : F041BetaKey) :=
      β q * phase ((l 2 : ℝ) / 64 * ((q.1.natAbs : ℝ) / Y) +
        (l 3 : ℝ) / 64 * ((q.2 : ℝ) / Z)) * phase (-(h q : ℝ) / (q.2 : ℝ))
    let φ := rightPattern ξ.1.2 ξ.2.2
    let v := packet z true labels (b₀ ∘ key) (h ∘ key) φ
    supportedInQuotientCompact z v ∧
      ∃ hv : MemLp v 2 (carrierPushforward z),
        hv.toLp v = f041B15_negativeAtom_cuspOneVector a k S i y p₁ t₀ H p Y Z negativeU negativeM l z ξ := by
  let T := f041SignedDyadicBetaCarrier a k S i y H p Y Z negativeU
  let β := f041ActualBeta a k S i y p₁ t₀ H p
  let h (q : F041BetaKey) := if negativeM then -(a.residue * q.1) else a.residue * q.1
  let Tz := T.filter (fun q => q.2 = z ∧ h q < 0)
  let enc : F041BetaKey ↪ ℕ := ⟨Encodable.encode, Encodable.encode_injective⟩
  let labels := Tz.map enc
  let key (r : ℕ) : F041BetaKey := (Encodable.decode r).getD (0, z)
  let b₀ (q : F041BetaKey) :=
    β q * phase ((l 2 : ℝ) / 64 * ((q.1.natAbs : ℝ) / Y) +
      (l 3 : ℝ) / 64 * ((q.2 : ℝ) / Z)) * phase (-(h q : ℝ) / (q.2 : ℝ))
  let φ := rightPattern ξ.1.2 ξ.2.2
  have hn (r : ℕ) (hr : r ∈ labels) : (h ∘ key) r ≠ 0 := by
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hr
    have decode : key (enc q) = q := by
      change (Encodable.decode (Encodable.encode q) : Option F041BetaKey).getD (0, z) = q
      rw [Encodable.encodek]
      rfl
    change h (key (enc q)) ≠ 0
    rw [decode]
    exact (Finset.mem_filter.mp hq).2.2.ne
  have hφ := right_test ξ.1.2 ξ.2.2
  exact ⟨marked_support z true labels _ _ hn φ hφ.1 hφ.2.1 hφ.2.2,
    packet_L2 z true labels _ _ hn φ hφ.1 hφ.2.1 hφ.2.2, rfl⟩

end ImbalancedChen.Part3.M001
end
