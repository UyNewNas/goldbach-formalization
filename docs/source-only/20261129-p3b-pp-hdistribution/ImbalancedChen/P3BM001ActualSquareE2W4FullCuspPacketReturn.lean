import ImbalancedChen.P3BM001ActualSquareE2W4PoissonFullCusp
import ImbalancedChen.P3BM001ActualSquareE2W4SpectralReturn

/-! F041, original (24)--(25). The complete cusp-one Fourier expansion
has a larger modulus carrier than the original smooth amplitude.
Sum the actual coprime spectral packets before restoring Fourier,
retaining the exact packet multiplicity loss and coefficient mass.
The remaining input is the actual full-cusp packet estimate, not an
estimate for the prematurely truncated geometric mode. -/

namespace ImbalancedChen.Part3.M001
noncomputable section
open Classical Finset CommonIntervalFourier OriginalSmoothPoissonTail
open ActualPoissonNormalizedFSourceOnly OriginalNonzeroCuspOneSource20261102
open P3Period64NativeReconstructionSourceOnly (actualCoeff spectralTest)
open P3NativePeriod64SamplingSourceOnly (D4)
open P3ActualWeightedSpectralBudgetSourceOnly
open P3ActualSampledLatticeSourceOnly (testWeight)
open SpectralReturn25
open scoped BigOperators
local notation "phase" => P3Period64NativeReconstructionSourceOnly.e

set_option maxHeartbeats 1600000 in
theorem f041ActualBeta_signedPoissonBlock_return_of_fullCusp_packet_estimates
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
      let Y₀ := spectralScale A P Y Z C
      let T₀ := A*P*Y/C^2
      let P₀ := P*C^4*Z/(A*P*Y+C^2*Z)
      let Bν := fun ν => Real.sqrt (∑ q ∈ f041CoprimePacketFibre a T ν, ‖β q‖^2)
      let Ball := Real.sqrt (∑ q ∈ T, ‖β q‖^2)
      let E := f041CoprimePacketIndices a T
      let improve := (C^2*Z)^(7/32:ℝ)*(Y+Z)^(1-7/32:ℝ)*(P+Z)^(1-2*(7/32:ℝ))
      let cost := eq24Cost A Y C P Z (7/32) E Bν Ball
      let row (l : D4 → ℤ) (q : F041BetaKey) := ∑ n ∈ I,
        let u : ℝ := q.1.natAbs
        let z : ℝ := q.2
        let h := if negativeM then -(a.residue * q.1) else a.residue * q.1
        (β q * phase ((l 2 : ℝ) / 64 * (u / Y) + (l 3 : ℝ) / 64 * (z / Z)) *
          phase (-(h : ℝ) / z)) *
          phase ((l 1 : ℝ) / 64 * ((n : ℝ) / P)) *
          ∑' c : ℕ, if hgate : 0 < c ∧ q.2.Coprime c then
            letI : NeZero c := ⟨hgate.1.ne'⟩
            ((1 / ((c : ℝ) * Real.sqrt z) : ℝ) : ℂ) *
              spectralTest l Y₀ (spectralArgument 1 n h.natAbs z c) *
              cuspOneMatrixSum q.2 c hgate.2 (n : ℤ) h
          else 0
      let U (l : D4 → ℤ) (ν : ℕ) := ((C*Real.sqrt Z : ℝ):ℂ) *
        ∑ q ∈ f041CoprimePacketFibre a T ν, row l q
      let W := ∑ q ∈ T, β q * f041BetaKernelSignedPoissonBlock a p q X j negativeM
      I.Nonempty →
      (∀ l ν, ν ∈ E → ‖U l ν‖^2 ≤
        K * (testWeight J₀ (l 0))^2 *
          (P₀ * (ordinary24 A Y P Z T₀ (7/32) ν + improve) * (Bν ν)^2)) →
      ‖(C/D : ℝ) • W‖^2 ≤ (K*(E.card:ℝ)*a.scale^ε) * cost ∧
      ‖W‖^2 + (K*(E.card:ℝ)*a.scale^ε) * (D^2*Y*Z*Ball^2) ≤
        (K*(E.card:ℝ)*a.scale^ε) * a.scale^(2*η) *
          eq25Cost A Y C D Z (7/32) E Bν Ball := by
  obtain ⟨x₀,hx₀,hfee⟩ := f041_occupied_signedPoisson_fourier_cost J₀ hε
  refine ⟨x₀,hx₀,?_⟩
  intro a k S i y p₁ t₀ H p Y Z K j negativeU negativeM ha hY hZ hx hK
    η X T β D C P A I Y₀ T₀ P₀ Bν Ball E improve cost row U W hOcc hPacket
  let σ : ℝ := if negativeM then -1 else 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hP : 0 < P := by dsimp [P]; positivity
  have hη : 0 ≤ η := by dsimp [η,budgetOrder]; positivity
  have hx1 : 1 ≤ a.scale := hx₀.trans hx
  have hρ : 0 ≤ P*D/C := by positivity
  have hσ : |σ| ≤ 1 := by cases negativeM <;> norm_num [σ]
  have hT := f041SignedDyadicBetaCarrier_subset a k S i y H p Y Z negativeU
  have hmass (ν : ℕ) : (Bν ν)^2 = ∑ q ∈ f041CoprimePacketFibre a T ν, ‖β q‖^2 :=
    Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
  have hBall : Ball^2 = ∑ q ∈ T, ‖β q‖^2 :=
    Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
  have hmassTotal : (∑ ν ∈ E, (Bν ν)^2) = Ball^2 := by
    simp_rw [hmass,hBall]
    exact f041ActualBeta_coprime_packet_mass_partition a k S i y p₁ t₀ H p T ha hT
  have hpartition (l : D4 → ℤ) : (∑ ν ∈ E, ∑ q ∈ f041CoprimePacketFibre a T ν, row l q) =
      ∑ q ∈ T, row l q := by
    simp only [f041CoprimePacketFibre,sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro q hq
    have hq0 : q.1.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (mem_filter.mp (hT hq)).2
    obtain ⟨ν,hν,hνunique⟩ :=
      f041_existsUnique_smooth_coprime_divisor a.residue.natAbs q.1.natAbs
        (Int.natAbs_ne_zero.mpr ha) hq0
    have hνmem : ν ∈ E := mem_filter.mpr ⟨mem_biUnion.mpr
      ⟨q,hq,Nat.mem_divisors.mpr ⟨hν.1,hq0⟩⟩,hν.2.1⟩
    calc
      _ = if ν ∣ q.1.natAbs ∧ Nat.Coprime (q.1.natAbs / ν) a.residue.natAbs
          then row l q else 0 := by
        apply sum_eq_single_of_mem ν hνmem
        intro μ hμ hμν
        apply if_neg
        intro hμq
        exact hμν (hνunique μ ⟨hμq.1,(mem_filter.mp hμ).2,hμq.2⟩)
      _ = _ := if_pos ⟨hν.1,hν.2.2⟩
  have hA0 : 0 ≤ A := Nat.cast_nonneg _
  have hT0 : 0 ≤ T₀ := div_nonneg (mul_nonneg (mul_nonneg hA0 hP.le) hY.le) (sq_nonneg _)
  have hP0 : 0 ≤ P₀ := div_nonneg
    (mul_nonneg (mul_nonneg hP.le (pow_nonneg hC.le _)) hZ.le)
    (add_nonneg (mul_nonneg (mul_nonneg hA0 hP.le) hY.le) (mul_nonneg (sq_nonneg _) hZ.le))
  have himprove : 0 ≤ improve :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (mul_nonneg (sq_nonneg _) hZ.le) _)
      (Real.rpow_nonneg (add_nonneg hY.le hZ.le) _))
      (Real.rpow_nonneg (add_nonneg hP.le hZ.le) _)
  have hord (ν : ℕ) : 0 ≤ ordinary24 A Y P Z T₀ (7/32) ν := by
    unfold ordinary24
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (mul_nonneg hA0 (Nat.cast_nonneg _)) _)
      (add_nonneg (add_nonneg (div_nonneg hY.le (Nat.cast_nonneg _)) hZ.le) hT0))
      (add_nonneg (add_nonneg hP.le hZ.le) hT0)
  have hcostSum : (∑ ν ∈ E, P₀ * (ordinary24 A Y P Z T₀ (7/32) ν + improve) * (Bν ν)^2) = cost := by
    change _ = P₀*((∑ ν ∈ E, ordinary24 A Y P Z T₀ (7/32) ν*(Bν ν)^2)+improve*Ball^2)
    calc
      _ = P₀ * (∑ ν ∈ E, (ordinary24 A Y P Z T₀ (7/32) ν*(Bν ν)^2 + improve*(Bν ν)^2)) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro ν _
        ring
      _ = _ := by rw [sum_add_distrib,← mul_sum,hmassTotal]
  have hcost : 0 ≤ cost := by
    rw [← hcostSum]
    exact sum_nonneg fun ν _ => mul_nonneg (mul_nonneg hP0 (add_nonneg (hord ν) himprove)) (sq_nonneg _)
  have hsumMode (l : D4 → ℤ) :
      ‖∑ ν ∈ E, U l ν‖^2 ≤ K*(E.card:ℝ)*(testWeight J₀ (l 0))^2*cost := by
    have ht := norm_sum_le E (U l)
    have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul E
      (r := fun ν => ‖U l ν‖) (f := fun _ => (1:ℝ)) (g := fun ν => ‖U l ν‖^2)
      (fun _ _ => zero_le_one) (fun _ _ => sq_nonneg _) (fun _ _ => by rw [one_mul])
    have hsq : ‖∑ ν ∈ E, U l ν‖^2 ≤ (∑ ν ∈ E, ‖U l ν‖)^2 :=
      pow_le_pow_left₀ (norm_nonneg _) ht 2
    have hsumBounds :
        (∑ ν ∈ E, ‖U l ν‖^2) ≤
          ∑ ν ∈ E, (K*(testWeight J₀ (l 0))^2) *
            (P₀*(ordinary24 A Y P Z T₀ (7/32) ν+improve)*(Bν ν)^2) :=
      sum_le_sum (fun ν hν => hPacket l ν hν)
    rw [← mul_sum,hcostSum] at hsumBounds
    calc
      _ ≤ (∑ ν ∈ E, ‖U l ν‖)^2 := hsq
      _ ≤ (E.card:ℝ)*(∑ ν ∈ E, ‖U l ν‖^2) := by simpa using hcs
      _ ≤ (E.card:ℝ)*(K*(testWeight J₀ (l 0))^2*cost) :=
        mul_le_mul_of_nonneg_left hsumBounds (Nat.cast_nonneg _)
      _ = _ := by ring
  let R := Real.sqrt (K*(E.card:ℝ)*cost)
  have hKcard : 0 ≤ K*(E.card:ℝ) := mul_nonneg hK (Nat.cast_nonneg _)
  have hKcost : 0 ≤ K*(E.card:ℝ)*cost := mul_nonneg hKcard hcost
  have hR2 : R^2 = K*(E.card:ℝ)*cost := Real.sq_sqrt hKcost
  have hMode (l : D4 → ℤ) : ‖∑ ν ∈ E, U l ν‖ ≤ testWeight J₀ (l 0)*R := by
    have hsq : ‖∑ ν ∈ E, U l ν‖^2 ≤ (testWeight J₀ (l 0)*R)^2 := by
      rw [mul_pow,hR2]
      calc
        _ ≤ K*(E.card:ℝ)*(testWeight J₀ (l 0))^2*cost := hsumMode l
        _ = _ := by ring
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by unfold testWeight; positivity)
      (Real.sqrt_nonneg _))).mp hsq
  have hsum := f041ActualBeta_signedPoissonBlock_hasSum_fullCusp a k S i y p₁ t₀ H p
    Y Z negativeU X j J₀ negativeM ha
  change HasSum (fun l => actualCoeff (P*D/C) σ l * ((D*Real.sqrt Z:ℝ):ℂ) *
    ∑ q ∈ T, row l q) W at hsum
  have hsum' : HasSum (fun l => actualCoeff (P*D/C) σ l * ∑ ν ∈ E, U l ν)
      ((C/D : ℝ) • W) := by
    have h := hsum.mul_left (((C/D:ℝ):ℂ))
    change HasSum _ (((C/D:ℝ):ℂ)*W)
    apply h.congr_fun
    intro l
    simp only [U,← mul_sum,hpartition]
    have hs : ((C/D:ℝ):ℂ)*((D*Real.sqrt Z:ℝ):ℂ) = ((C*Real.sqrt Z:ℝ):ℂ) := by
      rw [← Complex.ofReal_mul]
      congr 1
      field_simp [hD.ne']
    rw [← hs]
    ring
  obtain ⟨_,_,hws⟩ := actual_uniform_weighted_l1 J₀
  have hs := (hws (P*D/C) hρ σ hσ).1
  have hweights : HasSum (fun l : D4 → ℤ =>
      ‖actualCoeff (P*D/C) σ l‖ * testWeight J₀ (l 0)) (actualW (P*D/C) σ J₀) :=
    hs.hasSum
  have hmajor : HasSum (fun l : D4 → ℤ =>
      (‖actualCoeff (P*D/C) σ l‖ * testWeight J₀ (l 0)) * R)
      (actualW (P*D/C) σ J₀ * R) := hweights.mul_right _
  have hnorm := hsum'.norm_le_of_bounded hmajor (fun l => by
    rw [norm_mul]
    calc
      _ ≤ ‖actualCoeff (P*D/C) σ l‖ * (testWeight J₀ (l 0)*R) :=
        mul_le_mul_of_nonneg_left (hMode l) (norm_nonneg _)
      _ = _ := by ring)
  have hw2 : (actualW (P*D/C) σ J₀)^2 ≤ a.scale^ε := hfee a p j negativeM hx hOcc
  have h24 : ‖(C/D : ℝ) • W‖^2 ≤ (K*(E.card:ℝ)*a.scale^ε)*cost := by
    calc
      _ ≤ (actualW (P*D/C) σ J₀ * R)^2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ = (actualW (P*D/C) σ J₀)^2*(K*(E.card:ℝ)*cost) := by rw [mul_pow,hR2]
      _ ≤ a.scale^ε*(K*(E.card:ℝ)*cost) := mul_le_mul_of_nonneg_right hw2 hKcost
      _ = _ := by ring
  refine ⟨h24,?_⟩
  exact f041ActualBeta_signedPoissonBlock_return_of_eq24 a k S i y p₁ t₀ H p Y Z η
    (K*(E.card:ℝ)*a.scale^ε) j negativeU negativeM ha hY hZ hx1 hη
    (mul_nonneg hKcard (Real.rpow_nonneg (zero_le_one.trans hx1) ε)) hOcc h24

end
end ImbalancedChen.Part3.M001
