import ImbalancedChen.Part3ActualContinuousPacketSpectrum
import ImbalancedChen.P3BM001ActualSquareE2W4B15NegativeAtomContinuousBoundary

/-! The actual continuous component of the signed B15 pairing is the
original finite-row product with the two physical radial probes. -/
namespace ImbalancedChen.Part3.M001

noncomputable section
open Set MeasureTheory Complex Matrix
open scoped UpperHalfPlane MatrixGroups BigOperators
open Gamma0QuotientCellPushforward20261025a Gamma0ActualConstantMode20261025a
open ActualCuspDenominatorClasses20261110 ActualContinuousResolution20261112
open ActualContinuousPoincarePairing20261110 ActualContinuousClassFourier20261110
open OriginalContinuousPoincarePackets20261110 OriginalContinuousClassRemoval20261110
open PrescribedLogTensorCoefficients20261112 (Modes)
open PrescribedLogTensorWindows20261112 (pattern rightPattern pattern_test right_test)
open P3NativePeriod64SamplingSourceOnly (D4)
open CommonIntervalFourier

local notation "phase" => P3Period64NativeReconstructionSourceOnly.e

/-- For the same original signed B15 packets, the physical continuous
projection pairing has the literal marked rows in the infinity and
cusp-one frames and the same full-line measure. -/
theorem f041B15_negativeAtom_continuous_rows
    (a : MediumAtom) (k S : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ)
    (p₁ : ℕ × ℕ) (t₀ : ZMod (f041FourierPeriod a)) (H : ℝ)
    (p : F041W4Block) (Y Z : ℝ) (negativeU : Bool)
    (X : ℝ) (j : ℕ) (negativeM : Bool) (l : D4 → ℤ)
    (z : ℕ) [NeZero z] (ξ : Modes) :
    let V₁ := f041B15_negativeAtom_cuspOneVector a k S i y p₁ t₀ H p Y Z negativeU negativeM l z ξ
    let Vinf := f041B15_negativeAtom_infinityVector p X j l z ξ
    let D : ℝ := 2 ^ p.1
    let C : ℝ := 2 ^ p.2.1
    let P : ℝ := 2 ^ j
    let I := commonBlock (f041CommonPoissonCutoff D C X) j
    let w (n : ℕ) := phase ((l 1 : ℝ) / 64 * ((n : ℝ) / P))
    let ψ := pattern ξ.1.1 ξ.2.1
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
    let M (c : Parameters z) (t : ℝ) :=
      radialProbe 1 ψ t * markedRow I (fun n => star (w n)) (fun n => (n : ℤ))
        (fun n => nativeR c false n t)
    let N (c : Parameters z) (t : ℝ) :=
      radialProbe 1 φ t * markedRow labels (b₀ ∘ key) (h ∘ key) (fun n => nativeR c true n t)
    Integrable (fun t => ∑ c : Parameters z, M c t * star (N c t)) ∧
    inner ℂ ((centeredSpace z).starProjection Vinf) ((centeredSpace z).starProjection V₁) =
      ((4 * Real.pi)⁻¹ : ℝ) • ∫ t, ∑ c : Parameters z, M c t * star (N c t) := by
  classical
  intro V₁ Vinf D C P I w ψ T β h Tz enc labels key b₀ φ M N
  let F₀ := packet z false I (fun n => star (w n)) (fun n => (n : ℤ)) ψ
  let G₀ := packet z true labels (b₀ ∘ key) (h ∘ key) φ
  have hf₀ : ∃ hv : MemLp F₀ 2 (carrierPushforward z), hv.toLp F₀=Vinf :=
    (f041B15_negativeAtom_infinity_compact p X j l z ξ).2
  have hg₀ : ∃ hv : MemLp G₀ 2 (carrierPushforward z), hv.toLp G₀=V₁ :=
    (f041B15_negativeAtom_cuspOne_compact a k S i y p₁ t₀ H p Y Z negativeU negativeM l z ξ).2
  obtain ⟨hF₀,eF₀⟩ := hf₀
  obtain ⟨hG₀,eG₀⟩ := hg₀
  obtain ⟨F,G,_,_,hF,hG,eF,eG,hInt,hGram⟩ :=
    f041B15_negativeAtom_continuous_gram a k S i y p₁ t₀ H p Y Z negativeU X j negativeM l z ξ
  have hFe := hF.coeFn_toLp
  rw [eF.trans eF₀.symm] at hFe
  have hFae := hFe.symm.trans hF₀.coeFn_toLp
  have hGe := hG.coeFn_toLp
  rw [eG.trans eG₀.symm] at hGe
  have hGae := hGe.symm.trans hG₀.coeFn_toLp
  have hnM (n : ℕ) (hn : n ∈ I) : (n : ℤ) ≠ 0 := by
    have hn' : n ∈ Finset.Ico (2 ^ j) (min (2 ^ (j + 1)) (f041CommonPoissonCutoff D C X + 1)) := hn
    have hpos := (pow_pos (by decide : 0 < (2 : ℕ)) j).trans_le (Finset.mem_Ico.mp hn').1
    exact_mod_cast hpos.ne'
  have hnN (r : ℕ) (hr : r ∈ labels) : (h ∘ key) r ≠ 0 := by
    obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp hr
    change h ((Encodable.decode (Encodable.encode q) : Option F041BetaKey).getD (0, z)) ≠ 0
    rw [Encodable.encodek]
    exact (Finset.mem_filter.mp hq).2.2.ne
  obtain ⟨hψ,hψc,hψp⟩ := pattern_test ξ.1.1 ξ.2.1
  obtain ⟨hφ,hφc,hφp⟩ := right_test ξ.1.2 ξ.2.2
  have eM (c : Parameters z) (t : ℝ) : spectrum z F c t = M c t :=
    (spectrum_congr_ae z hFae c t).trans
      (packet_spectrum z false I (fun n => star (w n)) (fun n => (n : ℤ)) hnM ψ hψ hψc hψp c t).2
  have eN (c : Parameters z) (t : ℝ) : spectrum z G c t = N c t :=
    (spectrum_congr_ae z hGae c t).trans
      (packet_spectrum z true labels (b₀ ∘ key) (h ∘ key) hnN φ hφ hφc hφp c t).2
  simp_rw [eM,eN] at hInt hGram
  exact ⟨hInt,hGram⟩

end
end ImbalancedChen.Part3.M001
