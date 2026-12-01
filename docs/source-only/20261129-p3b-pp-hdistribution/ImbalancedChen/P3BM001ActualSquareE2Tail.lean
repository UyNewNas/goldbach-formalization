import ImbalancedChen.P3BM001ActualSquareE2
import ImbalancedChen.P3BM001CauchyMultiplier
import ImbalancedChen.Part3E1MediumCaps

/-!
The absolute CRT weight mass is polynomial on the original occupied
dyadic blocks. Consequently the signed Gevrey truncation error is an
arbitrary power saving on the actual carriers.
-/

namespace ImbalancedChen.Part3.M001

noncomputable section
open Classical Finset Filter
open scoped BigOperators

private theorem e2Tau_le (n : ℕ) : (n.divisors.card : ℝ) ≤ n := by
  have hsub : n.divisors ⊆ Ioc 0 n := by
    intro d hd
    exact mem_Ioc.mpr ⟨Nat.pos_of_mem_divisors hd,
      Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2) (Nat.mem_divisors.mp hd).1⟩
  exact_mod_cast (show n.divisors.card ≤ n by
    simpa only [Nat.card_Ioc, Nat.sub_zero] using card_le_card hsub)

private theorem e2Dyadic_upper (j n : ℕ) (hn : n ∈ dyadicCarrier j) :
    (n : ℝ) ≤ 2*(2:ℝ)^j := by
  simpa only [pow_succ,mul_comm] using (dyadicCarrier_real_bounds hn).2.le

private theorem e2SquareWeight_norm_le
    (a : MediumAtom) (j k q d r s n₁ n₂ : ℕ) {B : ℕ} {sigma kappa c0 : ℝ}
    (hAdm : MediumAdmissible B sigma kappa c0 a)
    (hd : d ∈ dyadicCarrier j) (hr : r ∈ dyadicCarrier k) (hs : s ∈ dyadicCarrier k)
    (hn₁ : n₁ ∈ a.alphaCarrier) (hn₂ : n₂ ∈ a.alphaCarrier) :
    ‖squareWeight a q d r s n₁ n₂ GevreyCutoff.cutoff‖ ≤
      (4*(2:ℝ)^j*(2:ℝ)^k)^2 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hα,_,_,_,h₂,h₃⟩ := hAdm
  let C := 4*(2:ℝ)^j*(2:ℝ)^k
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hLam (t : ℕ) (ht : t ∈ dyadicCarrier k) :
      ‖actualDispersionLambda a d t‖ ≤ C := by
    calc
      _ ≤ (d.divisors.card : ℝ)*(t.divisors.card : ℝ) :=
        literalLambda_norm_le a (fun u hu => (h₂ u hu).1) (fun u hu => (h₃ u hu).1) _ _ _ _ d t
      _ ≤ (d:ℝ)*(t:ℝ) := mul_le_mul (e2Tau_le d) (e2Tau_le t) (by positivity) (by positivity)
      _ ≤ (2*(2:ℝ)^j)*(2*(2:ℝ)^k) :=
        mul_le_mul (e2Dyadic_upper j d hd) (e2Dyadic_upper k t ht) (by positivity) (by positivity)
      _ = _ := by dsimp only [C]; ring
  let w := GevreyCutoff.cutoff ((q:ℝ)/a.Q1)
  obtain ⟨hw0,hw1⟩ := GevreyCutoff.cutoff_mem_Icc ((q:ℝ)/a.Q1)
  have hw : |w| ≤ 1 := by change |GevreyCutoff.cutoff ((q:ℝ)/a.Q1)|≤1; rwa [abs_of_nonneg hw0]
  have hleft : |w| * ‖actualDispersionLambda a d r‖ * ‖a.alpha n₁‖ ≤ C :=
    (mul_le_of_le_one_right (by positivity) (hα n₁ hn₁)).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hw).trans (hLam r hr))
  have hright : ‖actualDispersionLambda a d s‖ * ‖a.alpha n₂‖ ≤ C :=
    (mul_le_of_le_one_right (norm_nonneg _) (hα n₂ hn₂)).trans (hLam s hs)
  simp only [squareWeight,norm_mul,norm_star,Complex.norm_real,Real.norm_eq_abs,pow_two]
  exact mul_le_mul hleft hright (by positivity) hC

/-- A coarse absolute bound for the exact CRT row weights. The occupied
block condition follows from the original Lambda coefficient itself. -/
theorem actualSquareCRTWeightMass_le_polynomial (a : MediumAtom) (j k : ℕ) (T : ℝ)
    {B : ℕ} {sigma kappa c0 : ℝ} (hsigma : 0 ≤ sigma) (hAdm : MediumAdmissible B sigma kappa c0 a) :
    actualSquareCRTWeightMass a j k T ≤ 65536*a.scale^13 := by
  have hadm := hAdm
  obtain ⟨hU,hV,hQ,hQ2,hQ3,hXbig,_⟩ := hadm
  let x := a.scale
  let D : ℝ := (2:ℝ)^j
  let R : ℝ := (2:ℝ)^k
  have hx1 : 1 ≤ x := one_le_mul_of_one_le_of_one_le hU hV
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  by_cases hOcc : ∃ d ∈ dyadicCarrier j, ∃ r ∈ dyadicCarrier k,
      actualDispersionLambda a d r ≠ 0
  · obtain ⟨hD0,hR0⟩ := actualBlock_scale_bounds a _ _ j k hQ2 hQ3 hOcc
    have hXpos : Real.exp (Real.exp 1) < x := hXbig
    have hl : Real.exp 1 < Real.log x := by
      simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos (Real.exp 1)) hXpos
    have hll : 1 < Real.log (Real.log x) := by
      simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hl
    have hy : x^(1/Real.log (Real.log x)) ≤ x := by
      have h := Real.rpow_le_rpow_of_exponent_le hx1
        ((div_le_one (zero_lt_one.trans hll)).mpr hll.le)
      simpa only [Real.rpow_one] using h
    have hDcap : D ≤ x^2 := hD0.trans (pow_le_pow_left₀ (by positivity) hy 2)
    have ⟨hQx,hQ23x⟩ := medium_e1_factorLengths_le_scale hsigma hx1 hAdm
    have hRcap : R ≤ 4*x := by
      calc
        _ ≤ 4*a.Q2*a.Q3 := hR0
        _ = 4*(a.Q2*a.Q3) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hQ23x (by norm_num)
    have hUx : a.U ≤ x := by
      change a.U ≤ a.U*a.V
      exact le_mul_of_one_le_right (by positivity) hV
    have hqsub : primitiveSmoothMajorantCarrier a ⊆ Ioc 0 ⌊5*a.Q1/2⌋₊ := by
      intro q hq
      have h'q := (mem_filter.mp hq).1
      exact mem_Ioc.mpr ⟨smoothMajorantCarrier_pos hQ h'q,(mem_Icc.mp h'q).2⟩
    have hQcard : ((primitiveSmoothMajorantCarrier a).card : ℝ) ≤ 4*x := by
      calc
        _ ≤ (⌊5*a.Q1/2⌋₊:ℝ) := by
          exact_mod_cast (show (primitiveSmoothMajorantCarrier a).card ≤ ⌊5*a.Q1/2⌋₊ by
            simpa only [Nat.card_Ioc,Nat.sub_zero] using card_le_card hqsub)
        _ ≤ 5*a.Q1/2 := Nat.floor_le (by positivity)
        _ ≤ _ := by linarith
    have haSub : a.alphaCarrier ⊆ factorCarrier a.U := filter_subset _ _
    have hAcard : (a.alphaCarrier.card : ℝ) ≤ 2*x := by
      calc
        _ ≤ ((factorCarrier a.U).card : ℝ) := by exact_mod_cast card_le_card haSub
        _ ≤ 2*a.U := factorCarrier_card_le_two_mul hU
        _ ≤ _ := by linarith
    unfold actualSquareCRTWeightMass
    calc
      _ ≤ ∑ q ∈ primitiveSmoothMajorantCarrier a, ∑ d ∈ dyadicCarrier j,
          ∑ r ∈ dyadicCarrier k, ∑ s ∈ dyadicCarrier k,
            ∑ n₁ ∈ a.alphaCarrier, ∑ n₂ ∈ a.alphaCarrier, (4*D*R)^2 := by
        refine sum_le_sum fun q _ => sum_le_sum fun d hd => sum_le_sum fun r hr =>
          sum_le_sum fun s hs => sum_le_sum fun n₁ hn₁ => sum_le_sum fun n₂ hn₂ => ?_
        split_ifs
        · exact e2SquareWeight_norm_le a j k q d r s n₁ n₂ hAdm hd hr hs hn₁ hn₂
        · exact sq_nonneg _
      _ = ((primitiveSmoothMajorantCarrier a).card : ℝ)*D*R*R*
          (a.alphaCarrier.card:ℝ)*(a.alphaCarrier.card:ℝ)*(4*D*R)^2 := by
        simp only [sum_const,nsmul_eq_mul,dyadicCarrier_card_eq,Nat.cast_pow,Nat.cast_ofNat,D,R]
        ring
      _ ≤ (4*x)*x^2*(4*x)*(4*x)*(2*x)*(2*x)*(4*x^2*(4*x))^2 := by
        gcongr
      _ = _ := by change _ = 65536*x^13; ring
  · have hZero (d r : ℕ) (hd : d ∈ dyadicCarrier j) (hr : r ∈ dyadicCarrier k) :
        actualDispersionLambda a d r = 0 := by
      by_contra h
      exact hOcc ⟨d,hd,r,hr,h⟩
    have hz : actualSquareCRTWeightMass a j k T = 0 := by
      unfold actualSquareCRTWeightMass
      refine sum_eq_zero fun q _ => sum_eq_zero fun d hd => sum_eq_zero fun r hr =>
        sum_eq_zero fun s _ => sum_eq_zero fun n₁ _ => sum_eq_zero fun n₂ _ => ?_
      simp [squareWeight,hZero d r hd hr]
    rw [hz]
    positivity

/-- The absolute Fourier tail is a uniform arbitrary power saving after
paying the actual weights on the original dyadic blocks. -/
theorem exists_actualSquareFullCRTNonzero_retained_power_tail (A : ℕ) :
    ∃ X₀ : ℝ, ∀ {B : ℕ} {sigma kappa c0 : ℝ} {a : MediumAtom},
      0 ≤ sigma → MediumAdmissible B sigma kappa c0 a → X₀ ≤ a.scale →
      ∀ (j k : ℕ) (T : ℝ),
        ‖actualSquareFullCRTNonzero a j k T -
          actualSquareRetainedCRT a j k T (actualSquareE2Cutoff a j k)‖ ≤
          524288*a.scale^(-(A:ℝ)) := by
  obtain ⟨X₀,h⟩ := exists_actualSquareFullCRTNonzero_retained_tail (A+13)
  refine ⟨X₀,?_⟩
  intro B sigma kappa c0 a hsigma hAdm hx j k T
  have hx0 : 0 < a.scale := by
    unfold MediumAtom.scale
    exact mul_pos (zero_lt_one.trans_le hAdm.1) (zero_lt_one.trans_le hAdm.2.1)
  have hpow : a.scale^(-((A+13:ℕ):ℝ)) * a.scale^13 = a.scale^(-(A:ℝ)) := by
    rw [←Real.rpow_natCast _ 13,←Real.rpow_add hx0]
    push_cast
    congr 1
    ring
  calc
    _ ≤ 8*a.scale^(-((A+13:ℕ):ℝ))*actualSquareCRTWeightMass a j k T :=
      h hAdm hx j k T
    _ ≤ 8*a.scale^(-((A+13:ℕ):ℝ))*(65536*a.scale^13) :=
      mul_le_mul_of_nonneg_left (actualSquareCRTWeightMass_le_polynomial a j k T hsigma hAdm)
        (by positivity)
    _ = 524288*(a.scale^(-((A+13:ℕ):ℝ))*a.scale^13) := by ring
    _ = _ := by rw [hpow]

end
end ImbalancedChen.Part3.M001
