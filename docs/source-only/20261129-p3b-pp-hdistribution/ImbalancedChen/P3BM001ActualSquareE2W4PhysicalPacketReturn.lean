import ImbalancedChen.P3BM001ActualSquareE2W4PacketCardSubpower
import ImbalancedChen.P3BM001ActualSquareE2W4FullCuspPacketReturn
import ImbalancedChen.P3BM001ActualSquareE2RectangularW4
import Batteries.Tactic.OpenPrivate

/-! F041: instantiate the actual packet cardinal estimate in the
existing full-cusp return at the occupied rectangular W4 scales.
Zero coefficient blocks are handled without a spurious length cap.
The per-packet spectral estimate remains the sole analytic input;
all Fourier, packet-count and cutoff losses are paid with one epsilon. -/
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

open private f041Physical_atom_caps from ImbalancedChen.P3BM001ActualSquareE2PhysicalCaps
open private f041W3ActualF f041RowF from ImbalancedChen.P3BM001ActualSquareE2W3Count
open private f041RowF_natAbs from ImbalancedChen.P3BM001ActualSquareE2W4Fiber
open private source_output_bounds from ImbalancedChen.Part3LichtmanSignedDifferenceMultiplicity

set_option maxHeartbeats 1600000 in
theorem f041ActualBeta_signedPoissonBlock_return_physical
    (J₀ : ℕ) {κ ε : ℝ} (hκ : 0 ≤ κ) (hε : 0 < ε) :
    ∃ Kc x₀ : ℝ, 0 < Kc ∧ 1 ≤ x₀ ∧
      ∀ {B : ℕ} {σ c₀ : ℝ} (a : MediumAtom)
      (_ha : MediumAdmissible B σ κ c₀ a) (_hσ : 0 < σ)
      (J k d R1 R2 S1 S2 : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ)
      (p₁ : ℕ × ℕ) (t₀ : ZMod (f041FourierPeriod a)) 
      (p : F041W4Block) (Y Z K : ℝ) (j : ℕ) (negativeU negativeM : Bool)
      (_hj : J ∈ dyadicIndexCarrier (actualProductCap a))
      (_hk : k ∈ dyadicIndexCarrier (actualProductCap a))
      (_hd : 0 < d) (_hS1 : 0 < S1) (_hS1c : (S1:ℝ) ≤ 2*a.Q2)
      (_hp : p ∈ f041W4RectangularOccupiedBlocks a d R1 R2 S2 i)
      (_hRes : a.residue ≠ 0) (_hY : 0 < Y) (_hZ : 0 < Z)
      (_hx : x₀ ≤ a.scale) (_hK : 0 ≤ K),
      let H := actualSquareE2Cutoff a J k
      let η := (ε/4) / (budgetOrder J₀ : ℝ)
      let X := a.scale ^ η
      let T := f041SignedDyadicBetaCarrier a k S1 i y H p Y Z negativeU
      let β := f041ActualBeta a k S1 i y p₁ t₀ H p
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
        (K*a.scale^(ε/4)) * (testWeight J₀ (l 0))^2 *
          (P₀ * (ordinary24 A Y P Z T₀ (7/32) ν + improve) * (Bν ν)^2)) →
      ‖(C/D : ℝ) • W‖^2 ≤ (Kc*K*a.scale^ε) * cost ∧
      ‖W‖^2 ≤ (Kc*K*a.scale^ε) *
        eq25Cost A Y C D Z (7/32) E Bν Ball := by
  let e := ε/4
  let M := κ+32
  have he : 0 < e := by dsimp [e]; positivity
  have hM : 1 ≤ M := by dsimp [M]; linarith
  obtain ⟨Kc,hKc,hcard⟩ := f041ActualCoprimePacketIndices_subpower hM he
  obtain ⟨x₀,hx₀,hreturn⟩ := f041ActualBeta_signedPoissonBlock_return_of_fullCusp_packet_estimates J₀ he
  refine ⟨Kc,x₀,hKc,hx₀,?_⟩
  intro B σ c₀ a ha hσ J k d R1 R2 S1 S2 i y p₁ t₀ p Y Z K j negativeU negativeM
    hj hk hd hS1 hS1c hp hRes hY hZ hx hK
    H η X T β D C P A I Y₀ T₀ P₀ Bν Ball E improve cost row U W hOcc hPacket
  let x := a.scale
  obtain ⟨hx2,hUx,hQ1x,hQ2x,hQ3x⟩ := f041Physical_atom_caps ha hσ
  have hx1 : 1 ≤ x := by linarith
  have hxpos : 0 < x := by linarith
  have hC : 0 < C := by dsimp [C]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hP : 0 < P := by dsimp [P]; positivity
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
  have hcost : 0 ≤ cost := by
    change 0 ≤ P₀*((∑ ν ∈ E, ordinary24 A Y P Z T₀ (7/32) ν*(Bν ν)^2)+improve*Ball^2)
    exact mul_nonneg hP0 (add_nonneg (sum_nonneg fun ν _ => mul_nonneg (hord ν) (sq_nonneg _))
      (mul_nonneg himprove (sq_nonneg _)))
  let ret := eq25Cost A Y C D Z (7/32) E Bν Ball
  have hret : 0 ≤ ret := by
    change 0 ≤ (∑ ν ∈ E, ordinary25 A Y C D Z (7/32) ν*(Bν ν)^2) +
      (P3ZExceptionalSpectralPolynomial.exceptionalPolynomial Y C D Z (7/32)+D^2*Y*Z)*Ball^2
    apply add_nonneg
    · apply sum_nonneg
      intro ν _
      refine mul_nonneg ?_ (sq_nonneg _)
      unfold ordinary25
      exact mul_nonneg (Real.rpow_nonneg (mul_nonneg hA0 (Nat.cast_nonneg _)) _)
        (add_nonneg (mul_nonneg (mul_nonneg hC.le (add_nonneg (div_nonneg hY.le (Nat.cast_nonneg _)) hZ.le))
          (add_nonneg hC.le (mul_nonneg hD.le hZ.le))) (mul_nonneg (mul_nonneg hA0 hY.le) hZ.le))
    · apply mul_nonneg _ (sq_nonneg _)
      apply add_nonneg
      · unfold P3ZExceptionalSpectralPolynomial.exceptionalPolynomial
        positivity
      · exact mul_nonneg (mul_nonneg (sq_nonneg _) hY.le) hZ.le
  have hKx : 0 ≤ Kc*K*x^ε :=
    mul_nonneg (mul_nonneg hKc.le hK) (Real.rpow_nonneg hxpos.le _)
  by_cases hact : ∃ q ∈ T, β q ≠ 0
  · obtain ⟨q,hq,hβ⟩ := hact
    have hAc : A ≤ x^M := ha.2.2.2.2.2.2.2.1.trans
      (Real.rpow_le_rpow_of_exponent_le hx1 (by dsimp [M]; linarith))
    have hH := f041ActualSquareE2Cutoff_polyCap ha hσ hj hk
    have hS1x : (S1:ℝ) ≤ x^2 := by
      calc
        _ ≤ 2*x := hS1c.trans (by linarith)
        _ ≤ _ := by nlinarith [mul_nonneg hxpos.le (show 0 ≤ x-2 by linarith)]
    have hF : (2:ℝ)^p.2.2 ≤ 4*a.U/a.Q1 := by
      obtain ⟨w, hw, hwown⟩ := mem_image.mp hp
      obtain ⟨v,hv,hvw⟩ := mem_image.mp hw
      have hmag : v.1.1 ∈ Icc 1 (f041W3ActualF a d i) :=
        (mem_sigma.mp (mem_product.mp (mem_filter.mp hv).1).1).1
      have hvpos : 0 < v.1.1 := (mem_Icc.mp hmag).1
      have hF' : (f041W3ActualF a d i:ℝ) ≤ 4*a.U/a.Q1 := by
        have hcell : a.Q1/2 ≤ actualSquareE3CellQScale a i := by
          fin_cases i <;> simp [actualSquareE3CellQScale] <;> linarith [ha.2.2.1]
        have hd1 : (1:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
        have hden : a.Q1/2 ≤ actualSquareE3CellQScale a i*(d:ℝ) := by
          calc
            _ ≤ actualSquareE3CellQScale a i := hcell
            _ ≤ _ := by
              simpa using (mul_le_mul_of_nonneg_left hd1 (show 0 ≤ actualSquareE3CellQScale a i by linarith [ha.2.2.1]))
        have hdenpos : 0 < actualSquareE3CellQScale a i*(d:ℝ) := by linarith [ha.2.2.1]
        unfold f041W3ActualF
        refine (Nat.floor_le (div_nonneg (by linarith [ha.1]) hdenpos.le)).trans ?_
        apply (div_le_div_iff₀ hdenpos (by linarith [ha.2.2.1] : 0 < a.Q1)).2
        nlinarith [mul_nonneg (show 0 ≤ a.U by linarith [ha.1])
          (show 0 ≤ actualSquareE3CellQScale a i*(d:ℝ)-a.Q1/2 by linarith)]
      rw [← hwown, ← hvw]
      change (2:ℝ)^(Nat.log2 (f041RowF v).natAbs) ≤ _
      rw [f041RowF_natAbs]
      exact (show (2:ℝ)^v.1.1.log2 ≤ (v.1.1:ℝ) by
        exact_mod_cast (Nat.le_log2 hvpos.ne').mp (le_refl v.1.1.log2)).trans
          ((show (v.1.1:ℝ) ≤ (f041W3ActualF a d i:ℝ) by exact_mod_cast (mem_Icc.mp hmag).2).trans hF')
    have hFc : (2:ℝ)^p.2.2 ≤ x^3 := by
      calc
        _ ≤ 4*a.U/a.Q1 := hF
        _ ≤ 4*a.U := div_le_self (by linarith [ha.1]) ha.2.2.1
        _ ≤ 4*x := by linarith
        _ ≤ _ := by
          have hsq : (4:ℝ) ≤ x^2 := by nlinarith
          nlinarith only [mul_le_mul_of_nonneg_left hsq hxpos.le]
    have hqInfo := (mem_filter.mp hq).2
    change f041ActualBeta a k S1 i y p₁ t₀ H p q ≠ 0 at hβ
    rw [f041ActualBeta_eq_active] at hβ
    obtain ⟨v,hv,_⟩ := exists_ne_zero_of_sum_ne_zero hβ
    have hv' := mem_filter.mp hv
    have hGate := (mem_filter.mp hv'.1).2.1
    have hAbs : (1:ℤ) ≤ |f041W4H H v.1| := by
      have hn := abs_pos.mpr hGate.2.1
      omega
    have hH1 : 1 ≤ H := (show (1:ℝ) ≤ |(f041W4H H v.1:ℝ)| by exact_mod_cast hAbs).trans hGate.2.2
    have hSource := f041BetaPositiveTuple_mem a k S1 i y H p v hv'.1
      (by rw [hv'.2]; exact hqInfo.1)
    have hS1one : (1:ℝ) ≤ S1 := by exact_mod_cast hS1
    have hFone : (1:ℝ) ≤ (2:ℝ)^p.2.2 := one_le_pow₀ (by norm_num)
    have hsource := source_output_bounds hS1one hH1 hFone hSource
    rw [f041BetaPositiveTuple_output, hv'.2] at hsource
    have hYc : Y ≤ x^31 := by
      have h8 : (8:ℝ) ≤ x^3 := by
        have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (show 2 ≤ x from hx2) 3
        norm_num at h
        exact h
      calc
        _ ≤ (q.1.natAbs:ℝ) := hqInfo.2.2.1
        _ ≤ 8*(2:ℝ)^p.2.2*H*S1 := hsource.2.2.2.le
        _ ≤ x^3*x^3*x^23*x^2 := by
          exact mul_le_mul (mul_le_mul (mul_le_mul h8 hFc (by positivity) (by positivity))
            hH.2 hH.1.le (by positivity)) hS1x (by positivity) (by positivity)
        _ = _ := by ring
    have h2Y : 2*Y ≤ x^M := by
      calc
        _ ≤ x*x^31 := mul_le_mul hx2 hYc hY.le hxpos.le
        _ = x^32 := by ring
        _ ≤ x^M := by rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hx1 (by dsimp [M]; linarith)
    have hEc : (E.card:ℝ) ≤ Kc*x^e :=
      hcard a k S1 i y H p Y Z negativeU hx1 hRes hAc h2Y
    have hxE : 0 ≤ x^e := Real.rpow_nonneg hxpos.le _
    have hfee : K*x^e*(E.card:ℝ)*x^e ≤ Kc*K*x^(3*e) := by
      calc
        _ ≤ K*x^e*(Kc*x^e)*x^e :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hEc (mul_nonneg hK hxE)) hxE
        _ = Kc*K*(x^e*x^e*x^e) := by ring
        _ = _ := by rw [← Real.rpow_add hxpos,← Real.rpow_add hxpos]; congr 2; ring
    have horder : (2:ℝ) ≤ (budgetOrder J₀:ℝ) := by
      exact_mod_cast (show 2 ≤ budgetOrder J₀ by unfold budgetOrder; omega)
    have hη : 2*η ≤ e := by
      change 2*(e/(budgetOrder J₀:ℝ)) ≤ e
      rw [← mul_div_assoc]
      exact (div_le_iff₀ (show (0:ℝ)<(budgetOrder J₀:ℝ) by linarith)).mpr
        (by nlinarith [mul_le_mul_of_nonneg_right horder he.le])
    have hfee24 : K*x^e*(E.card:ℝ)*x^e ≤ Kc*K*x^ε :=
      hfee.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (by dsimp [e]; linarith)) (mul_nonneg hKc.le hK))
    have hfee25 : (K*x^e*(E.card:ℝ)*x^e)*x^(2*η) ≤ Kc*K*x^ε := by
      calc
        _ ≤ (Kc*K*x^(3*e))*x^(2*η) := mul_le_mul_of_nonneg_right hfee (Real.rpow_nonneg hxpos.le _)
        _ = Kc*K*x^(3*e+2*η) := by rw [mul_assoc,← Real.rpow_add hxpos]
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (by dsimp [e] at hη ⊢; linarith)) (mul_nonneg hKc.le hK)
    have h := hreturn a k S1 i y p₁ t₀ H p Y Z (K*x^e) j negativeU negativeM hRes hY hZ hx
      (mul_nonneg hK hxE) hOcc hPacket
    change ‖(C/D:ℝ) • W‖^2 ≤ (K*x^e*(E.card:ℝ)*x^e)*cost ∧
      ‖W‖^2 + (K*x^e*(E.card:ℝ)*x^e)*(D^2*Y*Z*Ball^2) ≤
        (K*x^e*(E.card:ℝ)*x^e)*x^(2*η)*ret at h
    have hzero : 0 ≤ (K*x^e*(E.card:ℝ)*x^e)*(D^2*Y*Z*Ball^2) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hK hxE) (Nat.cast_nonneg _)) hxE)
        (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hY.le) hZ.le) (sq_nonneg _))
    exact ⟨h.1.trans (mul_le_mul_of_nonneg_right hfee24 hcost),
      (le_add_of_nonneg_right hzero).trans (h.2.trans (mul_le_mul_of_nonneg_right hfee25 hret))⟩
  · have hz : ∀ q ∈ T, β q = 0 := fun q hq => by
      by_contra hne
      exact hact ⟨q,hq,hne⟩
    have hW : W = 0 := by
      dsimp only [W]
      exact sum_eq_zero fun q hq => by rw [hz q hq,zero_mul]
    rw [hW,smul_zero,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact ⟨mul_nonneg hKx hcost,mul_nonneg hKx hret⟩

end
end ImbalancedChen.Part3.M001
