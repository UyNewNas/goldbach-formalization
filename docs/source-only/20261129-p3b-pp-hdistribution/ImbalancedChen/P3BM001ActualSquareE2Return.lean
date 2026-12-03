import ImbalancedChen.P3BM001ActualSquareE3Return
import ImbalancedChen.P3BM001ActualSquareE2Tail
import Batteries.Tactic.OpenPrivate

/-! Return the actual E3 cell bounds through the literal reciprocal-d sum.
Keep the native V normalization and pay the original discarded CRT tail. -/
namespace ImbalancedChen.Part3.M001
noncomputable section
open Classical Finset Filter CommonIntervalFourier SpectralReturn25
open scoped BigOperators
open private f041Y f041Z f041SmoothPairs from ImbalancedChen.P3BM001ActualSquareE2Factors
open private f041OwnedSmoothCost_eventually from ImbalancedChen.P3BM001ActualSquareE2OwnedScale
open private actualE3PhysicalTerm actualE3Coefficient from ImbalancedChen.P3BM001ActualSquareE2

private theorem f041FixedD_eq_zero_of_empty_lambda (a : MediumAtom) (d k : ℕ) (T H : ℝ)
    (hz : ∀ r ∈ dyadicCarrier k, actualDispersionLambda a d r = 0) :
    actualSquareRetainedE3FixedD a d k T H = 0 := by
  unfold actualSquareRetainedE3FixedD
  refine sum_eq_zero fun q _ => sum_eq_zero fun r hr => sum_eq_zero fun s _ =>
    sum_eq_zero fun n₁ _ => sum_eq_zero fun n₂ _ => sum_eq_zero fun h _ => ?_
  simp [actualE3PhysicalTerm,actualE3Coefficient,hz r hr]

set_option maxHeartbeats 1500000 in
theorem f041ActualSquareE2_return {η σ κ : ℝ}
    (hη : 0 < η) (hσ : 0 < σ) (hσmax : σ < 1/100)
    (hκ : 0 ≤ κ) (hκmax : κ ≤ σ/100) :
    ∃ K x₀ : ℝ, 0 < K ∧ 1 < x₀ ∧
      ∀ {B : ℕ} {c₀ : ℝ} {a : MediumAtom}
        (_ha : MediumAdmissible B σ κ c₀ a) (_hc₀ : 0 < c₀)
        (j k sep : ℕ) (_hx : x₀ ≤ a.scale)
        (Kblock : ℝ) (_hKblock : 0 ≤ Kblock),
      let H := actualSquareE2Cutoff a j k
      let T := a.U/(Real.log a.scale)^sep
      let X := a.scale^η
      let P := f041SmoothPairs a
      let O := f041RoughOwnerBank a
      (∀ d ∈ dyadicCarrier j, (∃ w ∈ dyadicCarrier k, actualDispersionLambda a d w ≠ 0) →
        ∀ i : Fin 3,
        let lo := actualSquareE3CellLo a k i
        let hi := actualSquareE3CellHi a k H i
        ∀ y ∈ RectangularAbel.rectangle lo hi, ∀ (b₁ b₂ : ℕ),
        (b₁ = y (.inl 1) ∨ b₁ = lo (.inl 1)-1) →
        (b₂ = y (.inl 2) ∨ b₂ = lo (.inl 2)-1) →
        ∀ (t : ZMod (f041FourierPeriod a)), ∀ u₂ ∈ O, ∀ u₁ ∈ O, ∀ p₂ ∈ P, ∀ p₁ ∈ P,
        ∀ p ∈ f041W4RectangularOccupiedBlocks a d (2^u₁.2) (2^u₂.2) (2^u₂.1) i,
        ∀ (u v r : ℕ) (negativeU negativeM : Bool),
        (commonBlock (f041CommonPoissonCutoff ((2:ℝ)^p.1) ((2:ℝ)^p.2.1) X) r).Nonempty →
        let S := (2:ℕ)^u₁.1
        let β := f041ActualBeta a k S i y p₁ t H p
        let Tuv := f041SignedDyadicBetaCarrier a k S i y H p (2^u) (2^v) negativeU
        let Bν := fun ν => Real.sqrt (∑ q ∈ f041CoprimePacketFibre a Tuv ν, ‖β q‖^2)
        let Ball := Real.sqrt (∑ q ∈ Tuv, ‖β q‖^2)
        ‖∑ q ∈ Tuv, β q * f041BetaKernelSignedPoissonBlock a p q X r negativeM‖^2 ≤
          (Kblock*a.scale^(σ/280)) *
            eq25Cost (a.residue.natAbs:ℝ) (2^u) (2^p.2.1) (2^p.1) (2^v)
              (7/32) (f041CoprimePacketIndices a Tuv) Bν Ball) →
      let budget := K*(a.U^2/(a.Q1*(2:ℝ)^j))*(1+Real.sqrt (1+Real.sqrt Kblock))*a.scale^(-σ/2)
      ‖actualSquareRetainedCRT a j k T H‖/a.V ≤ budget ∧
        ‖actualSquareFullCRTNonzero a j k T‖/a.V ≤ budget := by
  let e := σ/10
  have he : 0 < e := by dsimp [e]; positivity
  obtain ⟨Ke,xe,hKe,hxe,hE3⟩ := f041ActualE3_cell_return hη he hσ hκ
  obtain ⟨xs,hxs⟩ := (f041OwnedSmoothCost_eventually he).exists_forall_of_atTop
  obtain ⟨xt,htail⟩ := exists_actualSquareFullCRTNonzero_retained_power_tail 1
  let K := 3*Ke+524288
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K,max xe (max xs xt),hK,hxe.trans_le (le_max_left _ _),?_⟩
  intro B c₀ a ha hc₀ j k sep hxlarge Kblock hKblock H T X P O hBlocks budget
  let x := a.scale
  let D : ℝ := 2^j
  let A := a.U^2/a.Q1
  let b := Real.sqrt (1+Real.sqrt Kblock)
  let ret := actualSquareRetainedCRT a j k T H
  let full := actualSquareFullCRTNonzero a j k T
  have hU : 0 < a.U := zero_lt_one.trans_le ha.1
  have hV : 0 < a.V := zero_lt_one.trans_le ha.2.1
  have hQ : 0 < a.Q1 := zero_lt_one.trans_le ha.2.2.1
  have hA : 0 < A := div_pos (sq_pos_of_pos hU) hQ
  have hx1 : 1 ≤ x := one_le_mul_of_one_le_of_one_le ha.1 ha.2.1
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  have hD : 0 < D := by dsimp [D]; positivity
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have hb1 : 1 ≤ 1+b := by linarith
  have hRes : a.residue ≠ 0 := by
    intro hz
    have hlow := ha.2.2.2.2.2.2.1
    rw [hz,Int.natAbs_zero,Nat.cast_zero] at hlow
    exact (not_le_of_gt (mul_pos hc₀ hx0)) hlow
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hH : 0 ≤ H := by dsimp [H,actualSquareE2Cutoff]; positivity
  have hbudget : 0 ≤ budget := by dsimp [budget,b,K]; positivity
  by_cases hOcc : ∃ d ∈ dyadicCarrier j, ∃ r ∈ dyadicCarrier k, actualDispersionLambda a d r ≠ 0
  · have hDcap : D ≤ x^e := by
      have hD0 := (actualBlock_scale_bounds a (f041Z a) (f041Y a) j k ha.2.2.2.1 ha.2.2.2.2.1 hOcc).1
      have hh := hxs x ((le_max_left xs xt).trans ((le_max_right xe _).trans hxlarge))
      have hlog : 1 ≤ Real.log x := by
        have hn := Real.log_le_log (Real.exp_pos (Real.exp 1)) ha.2.2.2.2.2.1.le
        rw [Real.log_exp] at hn
        exact (Real.one_le_exp_iff.mpr (by norm_num)).trans hn
      calc
        _ ≤ (f041Y a)^2 := hD0
        _ ≤ 5120*(f041Y a)^2*(Real.log x)^5 := by
          have hpow : 1 ≤ (Real.log x)^5 := one_le_pow₀ hlog
          calc
            _ = 1*(f041Y a)^2*1 := by ring
            _ ≤ _ := by gcongr; norm_num
        _ ≤ _ := hh
    have hDpay : x^(-σ) ≤ x^(-σ/2)/D := by
      apply (le_div_iff₀ hD).2
      calc
        _ ≤ x^(-σ)*x^e := by gcongr
        _ = x^(-σ+e) := by rw [← Real.rpow_add hx0]
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx1 (by dsimp [e]; linarith)
    have hcell (d : ℕ) (hd : d ∈ dyadicCarrier j) (i : Fin 3)
        (hw : ∃ w ∈ dyadicCarrier k, actualDispersionLambda a d w ≠ 0) :
        ‖actualSquareE3CellSource a d k T H i‖ ≤ Ke*A*(1+b)*x^(-σ) := by
      obtain ⟨w,hwk,hwLam⟩ := hw
      have h := (hE3 ha j k d w sep i hd hwk hwLam hRes ((le_max_left _ _).trans hxlarge) Kblock hKblock
        (by simpa only [show e/28=σ/280 by dsimp [e]; ring] using hBlocks d hd ⟨w,hwk,hwLam⟩ i)).2
      change ‖actualSquareE3CellSource a d k T H i‖ ≤
        Ke*A*x^e*(x^(-4*σ+5*κ)+b*x^((21*κ-15*σ)/4)) at h
      refine h.trans ?_
      have hfirst : x^(e+(-4*σ+5*κ)) ≤ x^(-σ) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by dsimp [e]; linarith)
      have hsecond : x^(e+(21*κ-15*σ)/4) ≤ x^(-σ) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by dsimp [e]; linarith)
      calc
        _ = Ke*A*(x^(e+(-4*σ+5*κ))+b*x^(e+(21*κ-15*σ)/4)) := by
          rw [Real.rpow_add hx0 e (-4*σ+5*κ),Real.rpow_add hx0 e ((21*κ-15*σ)/4)]
          ring
        _ ≤ Ke*A*(x^(-σ)+b*x^(-σ)) := by gcongr
        _ = _ := by ring
    let C₃ := Ke*A*(1+b)*x^(-σ)
    have hC₃ : 0 ≤ C₃ := by dsimp [C₃]; positivity
    have hfixed (d : ℕ) (hd : d ∈ dyadicCarrier j) :
        ‖actualSquareRetainedE3FixedD a d k T H‖ ≤ 3*C₃ := by
      by_cases hw : ∃ w ∈ dyadicCarrier k, actualDispersionLambda a d w ≠ 0
      · rw [actualSquareRetainedE3FixedD_eq_sum_cells a d k T H hQ.le]
        calc
          _ ≤ ∑ i : Fin 3, ‖actualSquareE3CellSource a d k T H i‖ := norm_sum_le _ _
          _ ≤ ∑ _ : Fin 3, C₃ := sum_le_sum fun i _ => hcell d hd i hw
          _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; norm_num
      · have hz (r : ℕ) (hr : r ∈ dyadicCarrier k) : actualDispersionLambda a d r = 0 := by
          by_contra h
          exact hw ⟨r,hr,h⟩
        rw [f041FixedD_eq_zero_of_empty_lambda a d k T H hz,norm_zero]
        positivity
    let M := (A/D)*(1+b)*x^(-σ/2)
    have hM : 0 ≤ M := by dsimp [M]; positivity
    have hret : ‖ret‖ ≤ (3*Ke)*a.V*M := by
      dsimp only [ret]
      rw [actualSquareRetainedCRT_eq_E3FixedD a j k T H hH ha]
      calc
        _ ≤ ∑ d ∈ dyadicCarrier j, (a.V/(d:ℝ))*‖actualSquareRetainedE3FixedD a d k T H‖ := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun d _ => ?_)
          simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,
            abs_of_nonneg (div_nonneg hV.le (Nat.cast_nonneg _)),le_rfl]
        _ ≤ ∑ _ ∈ dyadicCarrier j, (a.V/D)*(3*C₃) := by
          apply sum_le_sum
          intro d hd
          exact mul_le_mul (div_le_div_of_nonneg_left hV.le hD (dyadicCarrier_real_bounds hd).1)
            (hfixed d hd) (norm_nonneg _) (by positivity)
        _ = a.V*(3*C₃) := by
          rw [sum_const,nsmul_eq_mul,dyadicCarrier_card_eq,Nat.cast_pow,Nat.cast_ofNat]
          change D*(a.V/D*(3*C₃)) = _
          field_simp [hD.ne']
        _ = (3*Ke)*a.V*A*(1+b)*x^(-σ) := by dsimp only [C₃]; ring
        _ ≤ (3*Ke)*a.V*A*(1+b)*(x^(-σ/2)/D) := by gcongr
        _ = _ := by dsimp only [M]; ring
    have htailBound : ‖full-ret‖ ≤ 524288*a.V*M := by
      have htail₀ : ‖full-ret‖ ≤ 524288*x^(-1:ℝ) := by
        simpa only [Nat.cast_one] using htail hσ.le ha
          ((le_max_right xs xt).trans ((le_max_right xe _).trans hxlarge)) j k T
      have hD1 : D ≤ x := hDcap.trans
        ((Real.rpow_le_rpow_of_exponent_le hx1 (by dsimp [e]; linarith)).trans_eq (Real.rpow_one _))
      have hQsmall : a.Q1 < a.U*x^(-σ) := ha.2.2.2.2.2.2.2.2.1
      have hσx : x^(-σ) ≤ 1 := by
        simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hx1 (by linarith : -σ ≤ 0)
      have hQU : a.Q1 ≤ a.U := hQsmall.le.trans (mul_le_of_le_one_right hU.le hσx)
      have hUA : a.U ≤ A := (le_div_iff₀ hQ).2 (by rw [pow_two]; gcongr)
      have hratio : 1 ≤ a.V*(A/D) := by
        calc
          _ ≤ (a.V*A)/D := (le_div_iff₀ hD).2 (by
            rw [one_mul]
            exact hD1.trans ((mul_comm a.U a.V).le.trans (mul_le_mul_of_nonneg_left hUA hV.le)))
          _ = _ := by ring
      have hxTail : x^(-1:ℝ) ≤ x^(-σ/2) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      have hnormalized : x^(-1:ℝ) ≤ a.V*M := by
        calc
          _ ≤ 1*1*x^(-σ/2) := by simp only [one_mul]; exact hxTail
          _ ≤ (a.V*(A/D))*(1+b)*x^(-σ/2) := by gcongr
          _ = _ := by dsimp only [M]; ring
      calc
        _ ≤ 524288*x^(-1:ℝ) := htail₀
        _ ≤ 524288*(a.V*M) := mul_le_mul_of_nonneg_left hnormalized (by norm_num)
        _ = _ := by ring
    have hbudgetEq : budget = K*M := by dsimp only [budget,M,A,D,b,x]; ring
    rw [hbudgetEq]
    change ‖ret‖/a.V ≤ K*M ∧ ‖full‖/a.V ≤ K*M
    constructor
    · apply (div_le_iff₀ hV).2
      refine hret.trans ?_
      calc
        _ ≤ K*a.V*M := by
          have hk : 3*Ke ≤ K := by dsimp only [K]; exact le_add_of_nonneg_right (by norm_num)
          gcongr
        _ = _ := by ring
    · apply (div_le_iff₀ hV).2
      have h : full = ret+(full-ret) := by ring
      calc
        ‖full‖ = ‖ret+(full-ret)‖ := congrArg norm h
        _ ≤ ‖ret‖+‖full-ret‖ := norm_add_le _ _
        _ ≤ (3*Ke)*a.V*M+524288*a.V*M := add_le_add hret htailBound
        _ = _ := by dsimp only [K]; ring
  · have hzero (d r : ℕ) (hd : d ∈ dyadicCarrier j) (hr : r ∈ dyadicCarrier k) :
        actualDispersionLambda a d r = 0 := by
      by_contra h
      exact hOcc ⟨d,hd,r,hr,h⟩
    have hret : ret = 0 := by
      dsimp only [ret]
      rw [actualSquareRetainedCRT_eq_E3FixedD a j k T H hH ha]
      exact sum_eq_zero fun d hd => by
        rw [f041FixedD_eq_zero_of_empty_lambda a d k T H (fun r hr => hzero d r hd hr),mul_zero]
    have hfull : full = 0 := by
      unfold full actualSquareFullCRTNonzero actualDyadicSquareCRTRows
      refine sum_eq_zero fun q _ => sum_eq_zero fun d hd => sum_eq_zero fun r hr =>
        sum_eq_zero fun s _ => sum_eq_zero fun n₁ _ => sum_eq_zero fun n₂ _ => ?_
      simp [squareWeight,hzero d r hd hr]
    change ‖ret‖/a.V ≤ budget ∧ ‖full‖/a.V ≤ budget
    simpa only [hret,hfull,norm_zero,zero_div] using And.intro hbudget hbudget

end
end ImbalancedChen.Part3.M001
