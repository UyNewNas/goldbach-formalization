import ImbalancedChen.ActualSelectedPairFactorization

/-! Shared scalar successful-W supplier, extracted unchanged from the
existing P5 W16 factor proof; no P5 arithmetic or selector dependency. -/
namespace ImbalancedChen
noncomputable section
theorem actualW_success_monomials {x delta nu A a b c : ℝ}
    (hx : 1<x) (hA : 0<A) (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hnu : nu≤(153/256:ℝ)) (haA : a≤A)
    (hbB : b≤x^(2*nu-1)) (hcC : c≤x^(1-nu-2*delta)/A) :
    A^2*b*c^2≤x^(1-4*delta) ∧
      x^(7/32:ℝ)*A*a*b^5*c^2≤x^(2-4*delta) ∧
      (A*c/b)^(7/16:ℝ)*A*a*b^5*c^2≤x^(2-39*delta/8) := by
  have hx0 : 0<x := zero_lt_one.trans hx
  have hL : 0<Real.log x := Real.log_pos hx
  have hAc : A*c≤x^(1-nu-2*delta) := by
    have h := (le_div_iff₀ hA).1 hcC
    simpa only [mul_comm] using h
  have hlogAc := (Real.le_rpow_iff_log_le (mul_pos hA hc) hx0).1 hAc
  rw [Real.log_mul hA.ne' hc.ne'] at hlogAc
  have hlogb := (Real.le_rpow_iff_log_le hb hx0).1 hbB
  have hloga : Real.log a≤Real.log A := (Real.log_le_log_iff ha hA).2 haA
  have hnuL := mul_le_mul_of_nonneg_right hnu hL.le
  refine ⟨?_,?_,?_⟩
  · apply Real.le_rpow_of_log_le hx0
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) hb.ne']
    simp only [Real.log_pow, Nat.cast_ofNat]
    nlinarith only [hlogAc,hlogb]
  · apply Real.le_rpow_of_log_le hx0
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) ha.ne',Real.log_mul (by positivity) hA.ne',Real.log_rpow hx0]
    simp only [Real.log_pow, Nat.cast_ofNat]
    nlinarith only [hlogAc,hlogb,hloga,hnuL]
  · apply Real.le_rpow_of_log_le hx0
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) ha.ne',Real.log_mul (by positivity) hA.ne',
      Real.log_rpow (div_pos (mul_pos hA hc) hb),Real.log_div (mul_ne_zero hA.ne' hc.ne') hb.ne',
      Real.log_mul hA.ne' hc.ne']
    simp only [Real.log_pow, Nat.cast_ofNat]
    nlinarith only [hlogAc,hlogb,hloga,hnuL,hL.le]

end
end ImbalancedChen
