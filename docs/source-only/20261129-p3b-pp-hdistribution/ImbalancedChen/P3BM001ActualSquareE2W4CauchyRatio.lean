import ImbalancedChen.P3BM001ActualSquareE2W4ReducedPolynomial
import ImbalancedChen.Part3NonresonantManuscriptCostAlgebra

/-! Frozen `ana:ratio-table` with the two independent owners of the actual
rectangular W2 slice. Pay the zero Poisson mode once and use the original
medium hypotheses to bound the two retained ratios. -/
namespace ImbalancedChen.Part3.M001
noncomputable section
open Filter Finset SpectralReturn25 Part3NonresonantManuscriptCostAlgebra
open scoped BigOperators

set_option maxHeartbeats 1100000 in
theorem f041ActualBeta_rectangular_return_cauchyRatio
    {epsilon sigma kappa : ℝ} (he : 0 < epsilon) (hσ : 0 < sigma) (hκ : 0 ≤ kappa) :
    ∃ K x0 : ℝ, 0 < K ∧ 1 < x0 ∧
      ∀ {B : ℕ} {c0 : ℝ} {a : MediumAtom}
        (_ha : MediumAdmissible B sigma kappa c0 a)
        {j k d w sep b1 b2 : ℕ} {i : Fin 3} {y : E2GridIndex → ℕ}
        {t : ZMod (f041FourierPeriod a)} {p1 p2 u1 u2 : ℕ × ℕ}
        (p : F041W4Block) (Y Z : ℝ) (negativeU : Bool)
        (_hd : d ∈ dyadicCarrier j) (_hw : w ∈ dyadicCarrier k)
        (_hLam : actualDispersionLambda a d w ≠ 0)
        (_hSlice : f041W2RoughSlice a d k sep (actualSquareE2Cutoff a j k)
          i y b1 b2 t p1 p2 u1 u2 ≠ 0)
        (_hp : p ∈ f041W4RectangularOccupiedBlocks a d (2^u1.2) (2^u2.2) (2^u2.1) i)
        (_hRes : a.residue ≠ 0) (_hY : 0 < Y) (_hZ : 0 < Z) (_hlarge : x0 ≤ a.scale),
      let H := actualSquareE2Cutoff a j k
      let R := (2:ℕ)^u1.2
      let S := (2:ℕ)^u1.1
      let R' := (2:ℕ)^u2.2
      let S' := (2:ℕ)^u2.1
      let A : ℝ := a.residue.natAbs
      let T := f041SignedDyadicBetaCarrier a k S i y H p Y Z negativeU
      let β := f041ActualBeta a k S i y p1 t H p
      let Bν := fun ν => Real.sqrt (∑ q ∈ f041CoprimePacketFibre a T ν, ‖β q‖^2)
      let Ball := Real.sqrt (∑ q ∈ T, ‖β q‖^2)
      let W := eq25Cost A Y (2^p.2.1) (2^p.1) Z (7/32) (f041CoprimePacketIndices a T) Bν Ball
      let factor := a.U^2/(a.Q1^2*(R:ℝ)*R'*(S:ℝ)^2*S')
      let ratio := factor^2*W/(a.U^2/a.Q1)^4
      let d1 := D1 a.U a.V a.Q1 R S A (7/32)
      let d2 := D2 a.U a.V a.Q1 R S (7/32)
      ratio ≤ K*a.scale^epsilon*((1+A/a.scale)*d1+d2) ∧
        ratio ≤ (384*K)*a.scale^(epsilon+kappa-15*sigma) := by
  obtain ⟨K,x1,hK,hx1,hreduce⟩ := f041ActualBeta_rectangular_reduced_return he hσ hκ
  obtain ⟨x2,hx2⟩ := ((tendsto_rpow_atTop (show 0 < 8*sigma by positivity)).eventually_ge_atTop
    (4:ℝ)).exists_forall_of_atTop
  refine ⟨512*K,max x1 x2,by positivity,hx1.trans_le (le_max_left _ _),?_⟩
  intro B c0 a ha j k d w sep b1 b2 i y t p1 p2 u1 u2 p Y Z negativeU
    hd hw hLam hSlice hp hRes hY hZ hlarge H R S R' S' A T β Bν Ball W factor ratio d1 d2
  let θ : ℝ := 7/32
  let x := a.scale
  have hdata := ha
  obtain ⟨hU1,hV1,hQ1,hQ2,hQ3,_,_,hAc,_,hGeom,hD1cap,hD2cap,_⟩ := hdata
  have hU : 0 < a.U := zero_lt_one.trans_le hU1
  have hV : 0 < a.V := zero_lt_one.trans_le hV1
  have hQ : 0 < a.Q1 := zero_lt_one.trans_le hQ1
  have hx0 : 0 < x := mul_pos hU hV
  have hx : 1 ≤ x := one_le_mul_of_one_le_of_one_le hU1 hV1
  have hR : 0 < (R:ℝ) := by dsimp [R]; positivity
  have hS : 0 < (S:ℝ) := by dsimp [S]; positivity
  have hR' : 0 < (R':ℝ) := by dsimp [R']; positivity
  have hS' : 0 < (S':ℝ) := by dsimp [S']; positivity
  have hA1 : 1 ≤ A := by
    change (1:ℝ) ≤ (a.residue.natAbs:ℝ)
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hRes))
  have hA0 : 0 ≤ A := zero_le_one.trans hA1
  have hθ : 0 ≤ θ := by norm_num [θ]
  obtain ⟨z,hz,_,_,_,_⟩ := f041W2RoughSlice_nonzero_factors hSlice
  obtain ⟨hs,hr⟩ := mem_product.mp hz
  obtain ⟨hRcap,hScap⟩ := f041OccupiedRoughBlock_cap a R S
    ⟨z.2,by simpa only [R,dyadicCarrier,pow_succ,Nat.mul_comm] using hr⟩
    ⟨z.1,by simpa only [S,dyadicCarrier,pow_succ,Nat.mul_comm] using hs⟩
  have hwidth : (a.U*R)^2 ≤ x := by
    have h4 := hx2 x ((le_max_right x1 x2).trans hlarge)
    calc
      _ ≤ (a.U*(2*a.Q3))^2 := by gcongr
      _ = 4*(a.U^2*a.Q3^2) := by ring
      _ = 4*(a.U^2*1*a.Q3^2) := by ring
      _ ≤ 4*(a.U^2*a.Q2*a.Q3^2) := by gcongr
      _ ≤ 4*x^(1-8*sigma) := by gcongr
      _ ≤ x^(8*sigma)*x^(1-8*sigma) := by gcongr
      _ = _ := by rw [← Real.rpow_add hx0,show 8*sigma+(1-8*sigma)=1 by ring,Real.rpow_one]

  let cost := spectralCost a.U a.V a.Q1 R S A θ
  let N := normalizer a.U R S
  let Nrect := a.U^4*(R:ℝ)^2*(R':ℝ)^2*(S:ℝ)^4*(S':ℝ)^2
  have hN : 0 < N := by dsimp [N,normalizer]; positivity
  have hNrect : 0 < Nrect := by dsimp [Nrect]; positivity
  have hcost : 0 ≤ cost := by dsimp [cost,spectralCost]; positivity
  have hraw : W ≤ (K*x^epsilon)*cost := by
    have hh := hreduce ha p Y Z negativeU hd hw hLam hSlice hp hRes hY hZ
      ((le_max_left x1 x2).trans hlarge)
    dsimp only at hh
    have hY0 : (a.U/a.Q1)*(a.Q1*(R:ℝ)^2*(S:ℝ)^2/a.V)*S =
        a.U*(R:ℝ)^2*(S:ℝ)^3/a.V := by
      field_simp [hQ.ne',hV.ne']
    unfold cost spectralCost
    dsimp only
    rw [hY0]
    change W ≤ _
    convert hh using 1
    dsimp only [f041H0,θ,R,S,A,x]
    ring
  have hcompare : N ≤ 256*Nrect := by
    have hcmp := (f041W2RoughSlice_product_scales_comparable ha hSlice).1
    have hprod : (R:ℝ)*S ≤ 16*(R':ℝ)*S' := by
      dsimp [R,S,R',S']
      push_cast
      exact hcmp
    calc
      _ = (a.U^4*(R:ℝ)^2*(S:ℝ)^4)*((R:ℝ)*S)^2 := by dsimp [N,normalizer]; ring
      _ ≤ (a.U^4*(R:ℝ)^2*(S:ℝ)^4)*(16*(R':ℝ)*S')^2 := by gcongr
      _ = _ := by dsimp [Nrect]; ring
  have hNormEq : ratio = W/Nrect := by
    dsimp [ratio,factor,Nrect]
    field_simp [hU.ne',hQ.ne',hR.ne',hS.ne',hR'.ne',hS'.ne']
  have hcostRect : cost/Nrect ≤ 256*(cost/N) := by
    have hh := div_le_div_of_nonneg_left hcost hN hcompare
    calc
      _ = 256*(cost/(256*Nrect)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hh (by norm_num)
  have hnormalized : cost/N ≤ 2*((1+A/x)*d1+d2) :=
    completed_spectral_upper_bound hU hV hQ hR hS hA1 hθ hwidth
  have hratio : ratio ≤ (512*K)*x^epsilon*((1+A/x)*d1+d2) := by
    rw [hNormEq]
    calc
      _ ≤ (K*x^epsilon*cost)/Nrect := div_le_div_of_nonneg_right hraw hNrect.le
      _ = (K*x^epsilon)*(cost/Nrect) := by ring
      _ ≤ (K*x^epsilon)*(256*(cost/N)) := by gcongr
      _ ≤ (K*x^epsilon)*(256*(2*((1+A/x)*d1+d2))) := by gcongr
      _ = _ := by ring
  refine ⟨hratio,hratio.trans ?_⟩
  have hexp : x^(2-15*sigma)/x^2 = x^(-15*sigma) := by
    rw [show 2-15*sigma = -15*sigma+2 by ring,Real.rpow_add hx0, Real.rpow_two]
    field_simp [hx0.ne']
  have hbound1 : d1 ≤ 128*x^(-15*sigma) := by
    change A^θ*a.U*a.Q1*(R:ℝ)^2*(S:ℝ)^5/x^2 ≤ _
    calc
      _ ≤ A^θ*a.U*a.Q1*(2*a.Q3)^2*(2*a.Q2)^5/x^2 := by gcongr
      _ = 128*(A^θ*a.U*a.Q1*a.Q2^5*a.Q3^2)/x^2 := by ring
      _ ≤ 128*x^(2-15*sigma)/x^2 := by gcongr
      _ = _ := by rw [mul_div_assoc,hexp]
  have hbound2 : d2 ≤ 128*x^(-15*sigma) := by
    have h2 : (2:ℝ)^(2+2*θ) * 2^(5-2*θ) = 128 := by
      rw [← Real.rpow_add (by norm_num : 0 < (2:ℝ)),show (2+2*θ)+(5-2*θ)=(7:ℝ) by ring]
      calc
        _ = (2:ℝ)^(7:ℕ) := Real.rpow_natCast _ _
        _ = _ := by norm_num
    have hq2 : 0 ≤ a.Q2 := zero_le_one.trans hQ2
    have hq3 : 0 ≤ a.Q3 := zero_le_one.trans hQ3
    dsimp only [d2]
    rw [D2_eq_frozen hU hR hS]
    change a.U^(1+2*θ)*a.Q1*(R:ℝ)^(2+2*θ)*(S:ℝ)^(5-2*θ)/x^2 ≤ _
    calc
      _ ≤ a.U^(1+2*θ)*a.Q1*(2*a.Q3)^(2+2*θ)*(2*a.Q2)^(5-2*θ)/x^2 := by
        gcongr
      _ = 128*(a.U^(1+2*θ)*a.Q1*a.Q2^(5-2*θ)*a.Q3^(2+2*θ))/x^2 := by
        rw [Real.mul_rpow (by norm_num : 0 ≤ (2:ℝ)) hq3,
          Real.mul_rpow (by norm_num : 0 ≤ (2:ℝ)) hq2]
        linear_combination (a.U^(1+2*θ)*a.Q1*a.Q2^(5-2*θ)*a.Q3^(2+2*θ)/x^2)*h2
      _ ≤ 128*x^(2-15*sigma)/x^2 := by gcongr
      _ = _ := by rw [mul_div_assoc,hexp]
  have hκx : 1 ≤ x^kappa := Real.one_le_rpow hx hκ
  have hAdiv : A/x ≤ x^kappa := by
    have hh : A ≤ x^(1+kappa) := hAc
    rw [Real.rpow_add hx0,Real.rpow_one] at hh
    exact (div_le_iff₀ hx0).mpr (by simpa only [mul_comm] using hh)
  calc
    _ ≤ (512*K)*x^epsilon*((2*x^kappa)*(128*x^(-15*sigma))+
        x^kappa*(128*x^(-15*sigma))) := by
      have hsmall : 1+A/x ≤ 2*x^kappa := by linarith
      have hsmall' : 128*x^(-15*sigma) ≤ x^kappa*(128*x^(-15*sigma)) :=
        le_mul_of_one_le_left (by positivity) hκx
      have hd10 : 0 ≤ d1 := by dsimp [d1,D1]; positivity
      exact mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul hsmall hbound1 hd10 (by positivity))
          (hbound2.trans hsmall')) (by positivity)
    _ = _ := by
      rw [show epsilon+kappa-15*sigma=epsilon+kappa+(-15*sigma) by ring,
        Real.rpow_add hx0,Real.rpow_add hx0]
      ring

end
end ImbalancedChen.Part3.M001
