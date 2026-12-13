import V4S07PoissonBlock

/-! F041.S07: exact constant-only replacement in the existing native
three-factor loss budget. The three scale caps below are those already
proved by the active-packet native classical losses consumer, not new
external inputs. The DFT loss has been paid at the half exponent. -/
namespace ImbalancedChen.Part3.M001.F041Drappeau20261203
noncomputable section
open scoped NNReal

def v4_s07_paidCJ (CJ : ℝ≥0) (δ : ℝ) : ℝ :=
  (4:ℝ)^(7/32:ℝ) * v4_s07_constant CJ δ

theorem v4_s07_paidCJ_nonneg (CJ : ℝ≥0) (δ : ℝ) :
    0 ≤ v4_s07_paidCJ CJ δ := by
  unfold v4_s07_paidCJ v4_s07_constant
  positivity

theorem v4_s07_paid_product_budget
    {x M ε δ Z P Lc A : ℝ}
    (hx : 1 ≤ x) (hM : 0 < M) (_hε : 0 < ε)
    (hδ : 0 ≤ δ) (hd : δ ≤ (ε/8)/(44*M))
    (hZ : 0 ≤ Z) (hP : 0 ≤ P) (hLc : 0 ≤ Lc) (hA : 0 ≤ A)
    (hABL : 2*Z*A ≤ x^M)
    (hAfix : 2*Z*Lc ≤ x^M)
    (hJ : Z*P ≤ x^M)
    (CE CA : ℝ) (CJ : ℝ≥0) (hCE : 0 ≤ CE) (hCA : 0 ≤ CA) :
    (6*(CE*(2*Z*A)^δ)*(CA*(2*Z*Lc)^δ)) *
        (v4_s07_paidCJ CJ δ*(P*Z)^δ) ≤
      ((6*CE*CA)*v4_s07_paidCJ CJ δ)*x^(ε/8) := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hbudget : 3*M*δ ≤ ε/8 := by
    have h := (le_div_iff₀ (show 0 < 44*M by positivity)).mp hd
    have hn := mul_nonneg hM.le hδ
    nlinarith only [h,hn]
  let Qx := x^(M*δ)
  have hQ (u : ℝ) (hu0 : 0 ≤ u) (hu : u ≤ x^M) : u^δ ≤ Qx := by
    dsimp only [Qx]
    rw [Real.rpow_mul hx0.le]
    exact Real.rpow_le_rpow hu0 hu hδ
  have hQ3 : Qx^3 ≤ x^(ε/8) := by
    dsimp only [Qx]
    rw [← Real.rpow_mul_natCast hx0.le]
    apply Real.rpow_le_rpow_of_exponent_le hx
    push_cast
    linarith only [hbudget]
  let Cpaid := v4_s07_paidCJ CJ δ
  have hCpaid : 0 ≤ Cpaid := v4_s07_paidCJ_nonneg CJ δ
  have hE := mul_le_mul_of_nonneg_left (hQ _ (by positivity) hABL) hCE
  have hF := mul_le_mul_of_nonneg_left (hQ _ (by positivity) hAfix) hCA
  have hJ' : Cpaid*(P*Z)^δ ≤ Cpaid*Qx := by
    rw [mul_comm P Z]
    exact mul_le_mul_of_nonneg_left (hQ _ (by positivity) hJ) hCpaid
  calc
    _ ≤ (6*(CE*Qx)*(CA*Qx))*(Cpaid*Qx) :=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hE (by norm_num))
        hF (by positivity) (by positivity)) hJ' (by positivity) (by positivity)
    _ = ((6*CE*CA)*Cpaid)*Qx^3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hQ3 (by positivity)

#print axioms v4_s07_paidCJ_nonneg
#print axioms v4_s07_paid_product_budget
end
end ImbalancedChen.Part3.M001.F041Drappeau20261203
