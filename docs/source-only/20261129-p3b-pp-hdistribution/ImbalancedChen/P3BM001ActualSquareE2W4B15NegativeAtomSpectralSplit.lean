import ImbalancedChen.P3BM001ActualSquareE2W4B15NegativeAtomContinuousRows
import ImbalancedChen.Part3OriginalSpatialOrthogonalGram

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
open OriginalProjectedContinuousCovariance20261112 AllNormalizedCuspAnnihilator20261026b

local notation "phase" => P3Period64NativeReconstructionSourceOnly.e

local instance cuspComplete (N : ℕ) [NeZero N] : CompleteSpace (allFrameCuspSubspace N (NeZero.pos N)) :=
  (allFrameCuspSubspace_closed N _).completeSpace_coe

set_option maxHeartbeats 600000 in
/-- The original signed B15 geometric pairing splits into the actual cusp
projection and the literal continuous finite-row integral, in the
original cusp-one-first order. -/
theorem f041B15_negativeAtom_spectral_split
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
    Integrable (fun t => ∑ c : Parameters z, star (M c t) * N c t) ∧
    f041B15_negativeAtom_integral a k S i y p₁ t₀ H p Y Z negativeU X j negativeM l z ξ =
      inner ℂ ((allFrameCuspSubspace z (NeZero.pos z)).starProjection V₁)
        ((allFrameCuspSubspace z (NeZero.pos z)).starProjection Vinf) +
      ((4 * Real.pi)⁻¹ : ℝ) • ∫ t, ∑ c : Parameters z, star (M c t) * N c t := by
  classical
  intro V₁ Vinf D C P I w ψ T β h Tz enc labels key b₀ φ M N
  let Q (t : ℝ) := ∑ c : Parameters z, M c t * star (N c t)
  let Qrev (t : ℝ) := ∑ c : Parameters z, star (M c t) * N c t
  obtain ⟨integrable, gram⟩ : Integrable Q ∧
      inner ℂ ((centeredSpace z).starProjection Vinf) ((centeredSpace z).starProjection V₁) =
        ((4 * Real.pi)⁻¹ : ℝ) • ∫ t, Q t :=
    f041B15_negativeAtom_continuous_rows a k S i y p₁ t₀ H p Y Z negativeU X j negativeM l z ξ
  have flip (t : ℝ) : star (Q t) = Qrev t := by
    unfold Q Qrev
    rw [star_sum]
    apply Finset.sum_congr rfl
    intro c _
    rw [star_mul,star_star,mul_comm]
  have intFlip : star (∫ t, Q t) = ∫ t, Qrev t := by
    calc
      _ = ∫ t, star (Q t) := by
        simpa only [← Complex.star_def] using (integral_conj (f := Q)).symm
      _ = _ := integral_congr_ae (ae_of_all _ flip)
  have reversed :
      inner ℂ ((centeredSpace z).starProjection V₁) ((centeredSpace z).starProjection Vinf) =
        ((4 * Real.pi)⁻¹ : ℝ) • ∫ t, Qrev t := by
    calc
      _ = star (inner ℂ ((centeredSpace z).starProjection Vinf)
          ((centeredSpace z).starProjection V₁)) := by
        rw [Complex.star_def,inner_conj_symm]
      _ = _ := by rw [gram,star_smul,star_trivial,intFlip]
  have zeros := f041B15_negativeAtom_constant_projections_zero a k S i y p₁ t₀ H p Y Z
    negativeU X j negativeM l z ξ
  change (ℂ ∙ constantL2 z).starProjection V₁ = 0 ∧
    (ℂ ∙ constantL2 z).starProjection Vinf = 0 at zeros
  have split := spatial_orthogonal_gram z V₁ Vinf
  dsimp only at split
  rw [← continuous_projection_gram,zeros.1,zeros.2,inner_zero_left,zero_add,reversed] at split
  have starInt : Integrable (fun t => star (Q t)) := by
    change Integrable ((@RCLike.conjLIE ℂ _) ∘ Q)
    exact (@RCLike.conjLIE ℂ _).integrable_comp_iff.mpr integrable
  exact ⟨starInt.congr (ae_of_all _ flip),
    (f041B15_negativeAtom_eq_inner a k S i y p₁ t₀ H p Y Z negativeU X j negativeM l z ξ).trans split⟩

end
end ImbalancedChen.Part3.M001
