import ImbalancedChen.P3BM001ActualSquareE2RectangularW4
import ImbalancedChen.P3BM001ActualSquareE2W4RegularContinuousSubpower
import Batteries.Tactic.OpenPrivate

/-! F041: the finite-scale loss left by the height-dependent classical
large sieve, on the original rectangular W4 owner and an actual nonzero
beta row. No bound for an empty or zero-mass row is needed. -/
namespace ImbalancedChen.Part3.M001
noncomputable section
open Classical Finset
open RegularCumulativeShellPayment20261102 (regularBase)
open ActualPoissonNormalizedFSourceOnly (spectralScale)
open CommonIntervalFourier
open private f041Physical_atom_caps from ImbalancedChen.P3BM001ActualSquareE2PhysicalCaps
open private f041W4RectangularImage_geometry f041W4RectangularImage_scale_cap from
  ImbalancedChen.P3BM001ActualSquareE2RectangularW4
open private f041W3ActualF f041RowF from ImbalancedChen.P3BM001ActualSquareE2W3Count
open private f041RowF_natAbs from ImbalancedChen.P3BM001ActualSquareE2W4Fiber
open private source_output_bounds from ImbalancedChen.Part3LichtmanSignedDifferenceMultiplicity

/-- The squared loss multiplying the regular term of (24). This is the
loss in the actual continuous-packet estimate, also for the other two
regular components with the same scales. -/
private theorem regular_finite_loss
    {x M ε A P Y Z C z L : ℝ}
    (hx : 2 ≤ x) (hM : 1 ≤ M) (hε : 0 < ε)
    (hA : 1 ≤ A) (hP : 1 ≤ P) (hC : 1 ≤ C)
    (hY : 1/2 ≤ Y) (hZ : 1/2 ≤ Z)
    (hz : 0 ≤ z) (hzcap : z ≤ 2*Z) (hL : 0 ≤ L) (hLcap : L ≤ Y)
    (hAc : A ≤ x^M) (hPc : P ≤ x^M) (hYc : Y ≤ x^M)
    (hZc : Z ≤ x^M) (hCc : C ≤ x^M) :
    let δ := min (1/4 : ℝ) (ε/(44*M))
    let Y₀ := spectralScale A P Y Z C
    (regularBase Y₀)^(2*δ) * (z*L)^δ * (z*P)^δ *
      (1+|Real.log Y₀|)^2 ≤ (1+28*M/ε)^2 * x^ε := by
  intro δ Y₀
  let B := x^M
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hB : 2 ≤ B := hx.trans (by
    dsimp [B]
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx1 hM)
  have hB1 : 1 ≤ B := by linarith
  have hB0 : 0 < B := by linarith
  have hA0 : 0 < A := by linarith
  have hP0 : 0 < P := by linarith
  have hC0 : 0 < C := by linarith
  have hYp : 0 < Y := by linarith
  have hZp : 0 < Z := by linarith
  have hδ : 0 ≤ δ := le_min (by norm_num) (div_nonneg hε.le (by positivity))
  have hδcap : δ ≤ ε/(44*M) := min_le_right _ _
  have hδbudget : (22*M)*δ ≤ ε/2 := by
    have h := (le_div_iff₀ (show 0 < 44*M by positivity)).mp hδcap
    linarith only [h]
  have hsY0 : 0 < Y₀ := by
    dsimp [Y₀, spectralScale]
    positivity
  have hsNlo : (1/2 : ℝ) ≤ Real.sqrt (A*P*Y) := by
    have hap : 1 ≤ A*P := one_le_mul_of_one_le_of_one_le hA hP
    have hn : (1/2 : ℝ) ≤ A*P*Y := hY.trans (le_mul_of_one_le_left hYp.le hap)
    exact (Real.le_sqrt (by norm_num) (by positivity)).mpr (by nlinarith only [hn])
  have hsZlo : (1/2 : ℝ) ≤ Real.sqrt Z :=
    (Real.le_sqrt (by norm_num) hZp.le).mpr (by linarith)
  have hsNhi : Real.sqrt (A*P*Y) ≤ B^2 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hprod : A*P*Y ≤ B^3 := by
      calc
        _ ≤ B*B*B := mul_le_mul (mul_le_mul hAc hPc hP0.le hB0.le) hYc hYp.le (by positivity)
        _ = _ := by ring
    have hpow : B^3 ≤ B^4 := pow_le_pow_right₀ hB1 (by decide)
    nlinarith only [hprod, hpow]
  have hsZhi : Real.sqrt Z ≤ B := by
    refine Real.sqrt_le_iff.mpr ⟨hB0.le, ?_⟩
    have hb2 : B ≤ B^2 := by nlinarith [mul_nonneg hB0.le (sub_nonneg.mpr hB1)]
    exact hZc.trans hb2
  have hdenlo : (1/2 : ℝ) ≤ C*Real.sqrt Z :=
    hsZlo.trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) hC)
  have hdenhi : C*Real.sqrt Z ≤ B^2 := by
    calc
      _ ≤ B*B := mul_le_mul hCc hsZhi (Real.sqrt_nonneg _) hB0.le
      _ = _ := by ring
  have hnumlo : 1 ≤ 4*Real.pi*Real.sqrt (A*P*Y) := by
    have hpi : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
    nlinarith only [mul_le_mul hpi hsNlo (by norm_num : (0:ℝ) ≤ 1/2) Real.pi_pos.le]
  have hnumhi : 4*Real.pi*Real.sqrt (A*P*Y) ≤ B^6 := by
    have hpow : (16 : ℝ) ≤ B^4 := by
      have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hB 4
      norm_num at h
      exact h
    calc
      _ ≤ 16*B^2 := mul_le_mul (by linarith [Real.pi_lt_four]) hsNhi (Real.sqrt_nonneg _) (by norm_num)
      _ ≤ B^4*B^2 := mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = _ := by ring
  have hY0hi : Y₀ ≤ B^7 := by
    dsimp [Y₀, spectralScale]
    apply (div_le_iff₀ (by positivity)).mpr
    have hpow : 2*B^6 ≤ B^7 := by
      calc
        _ ≤ B*B^6 := mul_le_mul_of_nonneg_right hB (by positivity)
        _ = _ := by ring
    have h := mul_le_mul_of_nonneg_left hdenlo (show 0 ≤ B^7 by positivity)
    linarith only [hnumhi, hpow, h]
  have hY0lo : 1/B^7 ≤ Y₀ := by
    dsimp [Y₀, spectralScale]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have hpow : B^2 ≤ B^7 := pow_le_pow_right₀ hB1 (by decide)
    have h := mul_le_mul_of_nonneg_right hnumlo (show 0 ≤ B^7 by positivity)
    linarith only [hdenhi, hpow, h]
  have hlogB : Real.log B = M*Real.log x := Real.log_rpow hx0 _
  have hloghi : Real.log Y₀ ≤ 7*(M*Real.log x) := by
    have hh := Real.log_le_log hsY0 hY0hi
    simpa only [Real.log_pow, hlogB, Nat.cast_ofNat] using hh
  have hloglo : -(7*(M*Real.log x)) ≤ Real.log Y₀ := by
    have hh := Real.log_le_log (show 0 < 1/B^7 by positivity) hY0lo
    rw [one_div, Real.log_inv, Real.log_pow, hlogB] at hh
    simpa using hh
  have hlog : |Real.log Y₀| ≤ 7*M*Real.log x := by
    apply abs_le.mpr
    constructor <;> linarith only [hloghi, hloglo]
  have hlogpow : Real.log x ≤ x^(ε/4)/(ε/4) := by
    have hh := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx0 (ε/4))
    rw [Real.log_rpow hx0] at hh
    apply (le_div_iff₀ (by positivity : 0 < ε/4)).mpr
    nlinarith only [hh]
  have hlogpay : 1+|Real.log Y₀| ≤ (1+28*M/ε)*x^(ε/4) := by
    have hpow : 1 ≤ x^(ε/4) := Real.one_le_rpow hx1 (by positivity)
    have hh := mul_le_mul_of_nonneg_left hlogpow (show 0 ≤ 7*M by positivity)
    calc
      _ ≤ 1 + 7*M*Real.log x := add_le_add le_rfl hlog
      _ ≤ x^(ε/4) + 7*M*(x^(ε/4)/(ε/4)) := add_le_add hpow hh
      _ = _ := by ring
  have hK : regularBase Y₀ ≤ B^8 := by
    unfold regularBase
    apply max_le
    · exact one_le_pow₀ hB1
    · calc
        _ ≤ 2*B^7 := mul_le_mul_of_nonneg_left hY0hi (by norm_num)
        _ ≤ B*B^7 := mul_le_mul_of_nonneg_right hB (by positivity)
        _ = _ := by ring
  have hzB : z ≤ B^2 := by
    calc
      _ ≤ 2*Z := hzcap
      _ ≤ 2*B := mul_le_mul_of_nonneg_left hZc (by norm_num)
      _ ≤ B*B := mul_le_mul_of_nonneg_right hB hB0.le
      _ = _ := by ring
  have hzL : z*L ≤ B^3 := by
    calc
      _ ≤ B^2*B := mul_le_mul hzB (hLcap.trans hYc) hL (by positivity)
      _ = _ := by ring
  have hzP : z*P ≤ B^3 := by
    calc
      _ ≤ B^2*B := mul_le_mul hzB hPc hP0.le (by positivity)
      _ = _ := by ring
  have hpower : (regularBase Y₀)^(2*δ)*(z*L)^δ*(z*P)^δ ≤ x^(ε/2) := by
    have hK0 : 0 ≤ regularBase Y₀ := zero_le_one.trans (le_max_left _ _)
    calc
      _ ≤ (B^8)^(2*δ)*(B^3)^δ*(B^3)^δ :=
        mul_le_mul
          (mul_le_mul (Real.rpow_le_rpow hK0 hK (by positivity))
            (Real.rpow_le_rpow (mul_nonneg hz hL) hzL hδ)
            (by positivity) (by positivity))
          (Real.rpow_le_rpow (mul_nonneg hz hP0.le) hzP hδ)
          (by positivity) (by positivity)
      _ = B^(22*δ) := by
        simp only [← Real.rpow_natCast_mul hB0.le, ← Real.rpow_add hB0]
        congr 1
        push_cast
        ring
      _ = x^((22*M)*δ) := by
        dsimp only [B]
        rw [← Real.rpow_mul hx0.le]
        congr 1
        ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx1 hδbudget
  calc
    _ ≤ x^(ε/2)*((1+28*M/ε)*x^(ε/4))^2 :=
      mul_le_mul hpower (pow_le_pow_left₀ (by positivity) hlogpay 2) (by positivity) (by positivity)
    _ = _ := by
      rw [mul_pow, ← Real.rpow_mul_natCast hx0.le, show (ε/4)*((2:ℕ):ℝ) = ε/2 by ring,
        show x^(ε/2)*((1+28*M/ε)^2*x^(ε/2)) =
          (1+28*M/ε)^2*(x^(ε/2)*x^(ε/2)) by ring, ← Real.rpow_add hx0]
      congr 2
      ring

set_option maxHeartbeats 1200000 in
/-- The polynomial scales on the actual nonzero beta support. These are the
same caps used for the regular height loss, and also pay the native ABL and
exceptional large-sieve scale factors. -/
theorem f041ActualSpectralBlock_native_scale_caps
    {B : ℕ} {σ κ c₀ : ℝ} (a : MediumAtom)
    (ha : MediumAdmissible B σ κ c₀ a) (hσ : 0 < σ)
    (j k d R1 R2 S1 S2 : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ)
    (p₁ : ℕ × ℕ) (t : ZMod (f041FourierPeriod a))
    (p : F041W4Block) (Y Z η : ℝ) (r : ℕ) (negative : Bool)
    (hj : j ∈ dyadicIndexCarrier (actualProductCap a))
    (hk : k ∈ dyadicIndexCarrier (actualProductCap a))
    (hd : 0 < d) (hR1 : 0 < R1) (hR2 : 0 < R2) (hS1 : 0 < S1) (hS2 : 0 < S2)
    (hR1c : (R1:ℝ) ≤ 2*a.Q3) (hR2c : (R2:ℝ) ≤ 2*a.Q3)
    (hS1c : (S1:ℝ) ≤ 2*a.Q2) (hS2c : (S2:ℝ) ≤ 2*a.Q2)
    (hp : p ∈ f041W4RectangularOccupiedBlocks a d R1 R2 S2 i)
    (hRes : a.residue ≠ 0) (hη' : η ≤ 1) :
    let H := actualSquareE2Cutoff a j k
    let D : ℝ := 2^p.1
    let C : ℝ := 2^p.2.1
    let P : ℝ := 2^r
    let A : ℝ := a.residue.natAbs
    let T := f041SignedDyadicBetaCarrier a k S1 i y H p Y Z negative
    (commonBlock (f041CommonPoissonCutoff D C (a.scale^η)) r).Nonempty →
    ∀ q ∈ T, f041ActualBeta a k S1 i y p₁ t H p q ≠ 0 →
      2 ≤ a.scale ∧ 1 ≤ A ∧ A ≤ a.scale^(1+κ) ∧ 1 ≤ P ∧ 1 ≤ C ∧
      1/2 ≤ Y ∧ 1/2 ≤ Z ∧ Y ≤ a.scale^31 ∧ Z ≤ a.scale^6 ∧
      P ≤ a.scale^9 ∧ C ≤ a.scale^8 := by
  intro H D C P A T hOcc q hq hβ
  let x := a.scale
  obtain ⟨hx2,hUx,hQ1x,hQ2x,hQ3x⟩ := f041Physical_atom_caps ha hσ
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hX : 0 ≤ x^η := Real.rpow_nonneg hx0.le _
  have hD : 1 ≤ D := one_le_pow₀ (by norm_num)
  have hC : 1 ≤ C := one_le_pow₀ (by norm_num)
  have hP : 1 ≤ P := one_le_pow₀ (by norm_num)
  have hA : 1 ≤ A := by
    change (1:ℝ) ≤ (a.residue.natAbs:ℝ)
    exact_mod_cast Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hRes)
  have hAc : A ≤ x^(1+κ) := ha.2.2.2.2.2.2.2.1
  have hH := f041ActualSquareE2Cutoff_polyCap ha hσ hj hk
  have hS1x : (S1:ℝ) ≤ x^2 := by
    calc
      _ ≤ 2*x := hS1c.trans (by linarith)
      _ ≤ _ := by nlinarith [mul_nonneg (show 0 ≤ x by positivity) (show 0 ≤ x-2 by linarith)]
  have hCap : C ≤ 32*x^3 ∧ (2:ℝ)^p.2.2 ≤ 4*a.U/a.Q1 := by
    obtain ⟨w, hw, hwown⟩ := mem_image.mp hp
    have hg := f041W4RectangularImage_geometry a d R1 R2 S2 i ha.1 hR1 hR2 hS2 w hw
    have hc := (f041W4RectangularImage_scale_cap ha hσ d R1 R2 S2 i hR1c hR2c hS2c w hw).2
    constructor
    · dsimp only [C]
      rw [← hwown]
      have hlo := (Nat.le_log2 hg.2.1.ne').mp (le_refl w.2.1.log2)
      exact (show (2:ℝ)^w.2.1.log2 ≤ (w.2.1:ℝ) by exact_mod_cast hlo).trans hc
    · obtain ⟨v,hv,hvw⟩ := mem_image.mp hw
      have hmag : v.1.1 ∈ Icc 1 (f041W3ActualF a d i) :=
        (mem_sigma.mp (mem_product.mp (mem_filter.mp hv).1).1).1
      have hvpos : 0 < v.1.1 := (mem_Icc.mp hmag).1
      have hF : (f041W3ActualF a d i:ℝ) ≤ 4*a.U/a.Q1 := by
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
          ((show (v.1.1:ℝ) ≤ (f041W3ActualF a d i:ℝ) by exact_mod_cast (mem_Icc.mp hmag).2).trans hF)
  have hFc : (2:ℝ)^p.2.2 ≤ x^3 := by
    calc
      _ ≤ 4*a.U/a.Q1 := hCap.2
      _ ≤ 4*a.U := div_le_self (by linarith [ha.1]) ha.2.2.1
      _ ≤ 4*x := by linarith
      _ ≤ _ := by
        have hsq : (4:ℝ) ≤ x^2 := by nlinarith [show 2 ≤ x from hx2]
        nlinarith only [mul_le_mul_of_nonneg_left hsq hx0.le]
  have hCc : C ≤ x^8 := by
    have h32 : (32:ℝ) ≤ x^5 := by
      have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (show 2 ≤ x from hx2) 5
      norm_num at h
      exact h
    calc
      _ ≤ 32*x^3 := hCap.1
      _ ≤ x^5*x^3 := mul_le_mul_of_nonneg_right h32 (by positivity)
      _ = _ := by ring
  have hPc : P ≤ x^9 := by
    have h := (f041_occupied_commonPoissonBlock_scale p hX r hOcc).2
    change P*D/C ≤ x^η at h
    have hPD : P*D ≤ x^η*C := (div_le_iff₀ (by linarith : 0<C)).mp h
    calc
      _ ≤ P*D := le_mul_of_one_le_right (by linarith) hD
      _ ≤ x^η*C := hPD
      _ ≤ x*x^8 := mul_le_mul (by simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le hx1 hη') hCc (by linarith) hx0.le
      _ = _ := by ring
  have hqInfo := (mem_filter.mp hq).2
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
  have hYlo : (1/2:ℝ) ≤ Y := by
    have h1 : (1:ℝ) ≤ (q.1.natAbs:ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hqInfo.1)
    linarith only [h1, hqInfo.2.2.2.1]
  have hZlo : (1/2:ℝ) ≤ Z := by
    have h1 : (1:ℝ) ≤ (q.2:ℝ) := by exact_mod_cast hsource.1
    linarith only [h1, hqInfo.2.2.2.2.2.1]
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
  have hZc : Z ≤ x^6 := by
    have h4 : (4:ℝ) ≤ x^2 := by
      have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (show 2 ≤ x from hx2) 2
      norm_num at h
      exact h
    calc
      _ ≤ (q.2:ℝ) := hqInfo.2.2.2.2.1
      _ ≤ 4*(S1:ℝ)^2 := hsource.2.2.1.le
      _ ≤ x^2*(x^2)^2 := mul_le_mul h4 (pow_le_pow_left₀ (by positivity) hS1x 2)
        (by positivity) (by positivity)
      _ = _ := by ring
  exact ⟨hx2,hA,hAc,hP,hC,hYlo,hZlo,hYc,hZc,hPc,hCc⟩

set_option maxHeartbeats 1200000 in
/-- Apply the finite-scale loss payment to the actual rectangular W4
carrier. The nonzero beta witness is at the level being estimated. -/
theorem f041ActualRegularFiniteLoss_rectangular
    {κ ε : ℝ} (hκ : 0 ≤ κ) (hε : 0 < ε) :
    let M := κ+120
    let δ := min (1/4 : ℝ) (ε/(44*M))
    0 < δ ∧ δ ≤ 1/4 ∧ ∀ {B : ℕ} {σ c₀ : ℝ} (a : MediumAtom)
      (_ha : MediumAdmissible B σ κ c₀ a) (_hσ : 0 < σ)
      (j k d R1 R2 S1 S2 : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ)
      (p₁ : ℕ × ℕ) (t : ZMod (f041FourierPeriod a))
      (p : F041W4Block) (Y Z η : ℝ) (r ν : ℕ) (negative : Bool),
      j ∈ dyadicIndexCarrier (actualProductCap a) →
      k ∈ dyadicIndexCarrier (actualProductCap a) →
      0 < d → 0 < R1 → 0 < R2 → 0 < S1 → 0 < S2 →
      (R1:ℝ) ≤ 2*a.Q3 → (R2:ℝ) ≤ 2*a.Q3 →
      (S1:ℝ) ≤ 2*a.Q2 → (S2:ℝ) ≤ 2*a.Q2 →
      p ∈ f041W4RectangularOccupiedBlocks a d R1 R2 S2 i →
      a.residue ≠ 0 → 0 ≤ η → η ≤ 1 → 0 < ν →
      let H := actualSquareE2Cutoff a j k
      let D : ℝ := 2^p.1
      let C : ℝ := 2^p.2.1
      let P : ℝ := 2^r
      let A : ℝ := a.residue.natAbs
      let L := Y/(ν:ℝ)
      let Y₀ := spectralScale A P Y Z C
      let T := f041SignedDyadicBetaCarrier a k S1 i y H p Y Z negative
      (commonBlock (f041CommonPoissonCutoff D C (a.scale^η)) r).Nonempty →
      ∀ q ∈ T, f041ActualBeta a k S1 i y p₁ t H p q ≠ 0 →
      (regularBase Y₀)^(2*δ)*((q.2:ℝ)*L)^δ*((q.2:ℝ)*P)^δ*
        (1+|Real.log Y₀|)^2 ≤ (1+28*M/ε)^2*a.scale^ε := by
  intro M δ
  have hM : 1 ≤ M := by dsimp [M]; linarith
  refine ⟨lt_min (by norm_num) (by positivity), min_le_left _ _, ?_⟩
  intro B σ c₀ a ha hσ j k d R1 R2 S1 S2 i y p₁ t p Y Z η r ν negative
    hj hk hd hR1 hR2 hS1 hS2 hR1c hR2c hS1c hS2c hp hRes hη hη' hν H D C P A L Y₀ T hOcc q hq hβ
  obtain ⟨hx2,hA,hAc',hP,hC,hYlo,hZlo,hYc,hZc,hPc,hCc⟩ :=
    f041ActualSpectralBlock_native_scale_caps a ha hσ j k d R1 R2 S1 S2 i y p₁ t p
      Y Z η r negative hj hk hd hR1 hR2 hS1 hS2 hR1c hR2c hS1c hS2c hp hRes hη'
      hOcc q hq hβ
  let x := a.scale
  have hx1 : 1 ≤ x := by linarith
  have hAc : A ≤ x^M := hAc'.trans
    (Real.rpow_le_rpow_of_exponent_le hx1 (by dsimp [M]; linarith))
  have hqInfo := (mem_filter.mp hq).2
  have hL0 : 0 ≤ L := div_nonneg (by linarith) (Nat.cast_nonneg _)
  have hLcap : L ≤ Y := div_le_self (by linarith) (by exact_mod_cast hν)
  have widen (n : ℕ) (hn : (n:ℝ) ≤ M) (u : ℝ) (hu : u ≤ x^n) : u ≤ x^M :=
    hu.trans (by rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hx1 hn)
  exact regular_finite_loss hx2 hM hε hA hP hC hYlo hZlo (Nat.cast_nonneg _)
    hqInfo.2.2.2.2.2.1.le hL0 hLcap hAc
    (widen 9 (by dsimp [M]; linarith) P hPc)
    (widen 31 (by dsimp [M]; linarith) Y hYc)
    (widen 6 (by dsimp [M]; linarith) Z hZc)
    (widen 8 (by dsimp [M]; linarith) C hCc)

end
end ImbalancedChen.Part3.M001
