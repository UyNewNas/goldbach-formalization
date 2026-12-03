import ImbalancedChen.P3BM001ActualSquareE2W4PoissonSeparation
import ImbalancedChen.P3BM001ActualSquareE2W4SpectralReturn

/-! F041: restore the literal Fourier series in (24), then invoke the
existing (24)-to-(25) return. No spectral estimate is proved here;
the mode estimate remains at the identical geometric sum of the frozen
proof. The already certified weighted coefficient budget is consumed. -/

namespace ImbalancedChen.Part3.M001
noncomputable section
open Classical Finset CommonIntervalFourier CommonSmoothCutoff OriginalSmoothPoissonTail
  ActualPoissonNormalizedFSourceOnly P3Period64NativeReconstructionSourceOnly
open P3NativePeriod64SamplingSourceOnly (D4)
open P3ActualWeightedSpectralBudgetSourceOnly
open P3ActualSampledLatticeSourceOnly (testWeight)
open SpectralReturn25
open scoped BigOperators

set_option maxHeartbeats 1200000 in
theorem f041ActualBeta_signedPoissonBlock_return_of_mode_estimate
    (J₀ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ x₀ : ℝ, 1 ≤ x₀ ∧
      ∀ (a : MediumAtom) (k S : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ)
      (p₁ : ℕ × ℕ) (t₀ : ZMod (f041FourierPeriod a)) (H : ℝ)
      (p : F041W4Block) (Y Z K : ℝ) (j : ℕ) (negativeU negativeM : Bool)
      (_ha : a.residue ≠ 0) (_hY : 0 < Y) (_hZ : 0 < Z)
      (_hx : x₀ ≤ a.scale) (_hK : 0 ≤ K),
      let η := ε / (budgetOrder J₀ : ℝ)
      let X := a.scale ^ η
      let T := f041SignedDyadicBetaCarrier a k S i y H p Y Z negativeU
      let β := f041ActualBeta a k S i y p₁ t₀ H p
      let D : ℝ := 2^p.1
      let C : ℝ := 2^p.2.1
      let P : ℝ := 2^j
      let A : ℝ := a.residue.natAbs
      let I := commonBlock (f041CommonPoissonCutoff D C X) j
      let Bν := fun ν => Real.sqrt (∑ q ∈ f041CoprimePacketFibre a T ν, ‖β q‖^2)
      let Ball := Real.sqrt (∑ q ∈ T, ‖β q‖^2)
      let E := f041CoprimePacketIndices a T
      let cost := eq24Cost A Y C P Z (7/32) E Bν Ball
      let U (l : D4 → ℤ) := ∑ q ∈ T, ∑ c ∈ smoothMajorantCarrier C, if q.2.Coprime c then
        ∑ n ∈ I,
          let u : ℝ := q.1.natAbs
          let z : ℝ := q.2
          let m : ℤ := if negativeM then -(n : ℤ) else (n : ℤ)
          let t := spectralArgument A n u z c / spectralScale A P Y Z C
          (β q * P3Period64NativeReconstructionSourceOnly.e ((l 2 : ℝ) / 64 * (u / Y) + (l 3 : ℝ) / 64 * (z / Z))) *
            ((D * Real.sqrt Z / ((c : ℝ) * Real.sqrt z) : ℝ) : ℂ) *
            spectralMode l t * P3Period64NativeReconstructionSourceOnly.e ((l 1 : ℝ) / 64 * ((n : ℝ) / P)) *
            kloosterman c (m * inverseResidue c (q.2 : ℤ)) (a.residue * q.1)
        else 0
      let W := ∑ q ∈ T, β q * f041BetaKernelSignedPoissonBlock a p q X j negativeM
      I.Nonempty →
      (∀ l, ‖U l‖ ≤ (D/C) * testWeight J₀ (l 0) * Real.sqrt (K * cost)) →
      ‖(C/D : ℝ) • W‖^2 ≤ (K * a.scale^ε) * cost ∧
      ‖W‖^2 + (K * a.scale^ε) * (D^2*Y*Z*Ball^2) ≤
        (K * a.scale^ε) * a.scale^(2*η) * eq25Cost A Y C D Z (7/32) E Bν Ball := by
  obtain ⟨x₀, hx₀, hfee⟩ := f041_occupied_signedPoisson_fourier_cost J₀ hε
  refine ⟨x₀,hx₀,?_⟩
  intro a k S i y p₁ t₀ H p Y Z K j negativeU negativeM ha hY hZ hx hK
    η X T β D C P A I Bν Ball E cost U W hOcc hMode
  let σ : ℝ := if negativeM then -1 else 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hP : 0 < P := by dsimp [P]; positivity
  have hA : 0 < A := Nat.cast_pos.mpr (Int.natAbs_pos.mpr ha)
  have hη : 0 ≤ η := by dsimp [η,budgetOrder]; positivity
  have hx1 : 1 ≤ a.scale := hx₀.trans hx
  have hρ : 0 ≤ P*D/C := by positivity
  have hσ : |σ| ≤ 1 := by cases negativeM <;> norm_num [σ]
  have hsum := f041ActualBeta_signedPoissonBlock_hasSum a k S i y p₁ t₀ H p Y Z negativeU X j J₀ negativeM ha
  change HasSum (fun l => actualCoeff (P*D/C) σ l * U l) W at hsum
  obtain ⟨_, _, hws⟩ := actual_uniform_weighted_l1 J₀
  have hs := (hws (P*D/C) hρ σ hσ).1
  have hweights : HasSum (fun l : D4 → ℤ =>
      ‖actualCoeff (P*D/C) σ l‖ * testWeight J₀ (l 0)) (actualW (P*D/C) σ J₀) := by
    exact hs.hasSum
  let R := Real.sqrt (K*cost)
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hmajor : HasSum (fun l : D4 → ℤ =>
      (‖actualCoeff (P*D/C) σ l‖ * testWeight J₀ (l 0)) * ((D/C)*R))
      (actualW (P*D/C) σ J₀ * ((D/C)*R)) := hweights.mul_right _
  have hnorm := hsum.norm_le_of_bounded hmajor (fun l => by
    rw [norm_mul]
    calc
      _ ≤ ‖actualCoeff (P*D/C) σ l‖ * ((D/C)*testWeight J₀ (l 0)*R) :=
        mul_le_mul_of_nonneg_left (hMode l) (norm_nonneg _)
      _ = _ := by ring)
  have hnorm' : ‖(C/D : ℝ) • W‖ ≤ actualW (P*D/C) σ J₀ * R := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hC hD)]
    calc
      _ ≤ (C/D)*(actualW (P*D/C) σ J₀ * ((D/C)*R)) :=
        mul_le_mul_of_nonneg_left hnorm (by positivity)
      _ = _ := by field_simp [hC.ne',hD.ne']
  have hcost : 0 ≤ cost := by
    dsimp only [cost,eq24Cost,ordinary24]
    positivity
  have hR2 : R^2 = K*cost := Real.sq_sqrt (mul_nonneg hK hcost)
  have hw : 0 ≤ actualW (P*D/C) σ J₀ := actualW_nonneg _ _ _
  have hw2 : (actualW (P*D/C) σ J₀)^2 ≤ a.scale^ε :=
    hfee a p j negativeM hx hOcc
  have h24 : ‖(C/D : ℝ) • W‖^2 ≤ (K*a.scale^ε)*cost := by
    calc
      _ ≤ (actualW (P*D/C) σ J₀ * R)^2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm' 2
      _ = (actualW (P*D/C) σ J₀)^2*(K*cost) := by rw [mul_pow,hR2]
      _ ≤ a.scale^ε*(K*cost) := mul_le_mul_of_nonneg_right hw2 (mul_nonneg hK hcost)
      _ = _ := by ring
  refine ⟨h24,?_⟩
  exact f041ActualBeta_signedPoissonBlock_return_of_eq24 a k S i y p₁ t₀ H p Y Z η
    (K*a.scale^ε) j negativeU negativeM ha hY hZ hx1 hη
    (mul_nonneg hK (Real.rpow_nonneg (zero_le_one.trans hx1) ε)) hOcc h24

end
end ImbalancedChen.Part3.M001
