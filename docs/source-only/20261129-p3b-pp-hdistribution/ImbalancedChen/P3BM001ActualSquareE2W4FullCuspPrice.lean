import ImbalancedChen.P3BM001ActualSquareE2W4FullCuspClassicalReturn
import ImbalancedChen.P3BM001ActualSquareE2W4PhysicalPacketReturn
import Batteries.Tactic.OpenPrivate

/-! The two prices of the classical full-cusp return fit the single
allowance of the physical packet return. The normalized test and
spectral input constants retain their own documented allowances. -/
namespace ImbalancedChen.Part3.M001
noncomputable section
open Finset CommonIntervalFourier SpectralReturn25
open P3ActualSampledLatticeSourceOnly (testWeight)
open ActualPoissonNormalizedFSourceOnly (spectralScale)
open RegularCumulativeShellPayment20261102 (regularBase)
open private f041Physical_atom_caps from ImbalancedChen.P3BM001ActualSquareE2PhysicalCaps
open private f041W4RectangularImage_geometry f041W4RectangularImage_scale_cap from
  ImbalancedChen.P3BM001ActualSquareE2RectangularW4

set_option maxHeartbeats 1200000 in
theorem f041ActualFullCusp_price_uniform
    {B : ℕ} {σ κ c₀ ε : ℝ} (a : MediumAtom)
    (ha : MediumAdmissible B σ κ c₀ a) (hσ : 0 < σ) (hκ : 0 ≤ κ) (hε : 0 < ε)
    (J₀ j k d R1 R2 S1 S2 : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ)
    (p₁ : ℕ × ℕ) (t₀ : ZMod (f041FourierPeriod a)) (p : F041W4Block)
    (Y Z η : ℝ) (r ν : ℕ) (negativeU : Bool) (ell₀ : ℤ)
    (hj : j ∈ dyadicIndexCarrier (actualProductCap a))
    (hk : k ∈ dyadicIndexCarrier (actualProductCap a))
    (hd : 0 < d) (hR1 : 0 < R1) (hR2 : 0 < R2) (hS1 : 0 < S1) (hS2 : 0 < S2)
    (hR1c : (R1:ℝ) ≤ 2*a.Q3) (hR2c : (R2:ℝ) ≤ 2*a.Q3)
    (hS1c : (S1:ℝ) ≤ 2*a.Q2) (hS2c : (S2:ℝ) ≤ 2*a.Q2)
    (hp : p ∈ f041W4RectangularOccupiedBlocks a d R1 R2 S2 i)
    (hRes : a.residue ≠ 0) (hη : 0 ≤ η) (hη' : η ≤ 1) (hZ1 : 1 ≤ Z)
    (Ctest KABL KN KM CE KEA KEN KEM Creg Cexc Greg Gexc : ℝ)
    (hCtest : 0 ≤ Ctest) (hCE : 0 ≤ CE)
    (hReg : 0 ≤ (4*KABL*KN)*KM) (hExc : 0 ≤ (6*KEA*KEN)*KEM)
    (hGreg : 0 ≤ Greg) (hGexc : 0 ≤ Gexc)
    (htReg : Ctest ≤ Creg*testWeight J₀ ell₀) (htExc : CE ≤ Cexc*testWeight J₀ ell₀)
    (hmReg : (4*KABL*KN)*KM ≤ Greg*a.scale^(ε/8))
    (hmExc : (6*KEA*KEN)*KEM ≤ Gexc*a.scale^(ε/8)) :
    let M := κ+120
    let H := actualSquareE2Cutoff a j k
    let D : ℝ := 2^p.1
    let C : ℝ := 2^p.2.1
    let P : ℝ := 2^r
    let A : ℝ := a.residue.natAbs
    let Y₀ := spectralScale A P Y Z C
    let T₀ := A*P*Y/C^2
    let P₀ := P*C^4*Z/(A*P*Y+C^2*Z)
    let improve := (C^2*Z)^((7:ℝ)/32)*(Y+Z)^(1-(7:ℝ)/32)*(P+Z)^(1-2*((7:ℝ)/32))
    let Q := P₀*(ordinary24 A Y P Z T₀ (7/32) ν+improve)
    let T := f041SignedDyadicBetaCarrier a k S1 i y H p Y Z negativeU
    let β := f041ActualBeta a k S1 i y p₁ t₀ H p
    let Bsq := ∑ q ∈ f041CoprimePacketFibre a T ν, ‖β q‖^2
    let regPrice := (2*256^2*1540^2:ℝ)*Ctest^2*(4*KABL*KN)*KM*
      (1+28*M/(ε/8))^2*a.scale^(ε/8)
    let excPrice := 256*CE^2*(6*KEA*KEN)*KEM*(1+|Real.log Y₀|)^2*
      (2+Real.log (period r))^2
    let K := 2*((2*256^2*1540^2:ℝ)*Creg^2*Greg*(1+28*M/(ε/8))^2 +
      256*Cexc^2*Gexc*(2*(1+28*M/(ε/16))^2)*(2+Real.log 5+9/(ε/32))^2)
    0 ≤ K ∧ ((commonBlock (f041CommonPoissonCutoff D C (a.scale^η)) r).Nonempty →
    2*(regPrice+excPrice)*Q*Bsq ≤ (K*a.scale^(ε/4))*(testWeight J₀ ell₀)^2*(Q*Bsq)) := by
  classical
  intro M H D C P A Y₀ T₀ P₀ improve Q T β Bsq regPrice excPrice K
  refine ⟨by dsimp [K]; positivity, ?_⟩
  intro hOcc
  by_cases hmass : Bsq = 0
  · simp [hmass]
  have hmass0 : 0 ≤ Bsq := sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨q,hq,hβ⟩ := exists_ne_zero_of_sum_ne_zero hmass
  have hqT : q ∈ T := (mem_filter.mp hq).1
  have hβq : β q ≠ 0 := fun h => hβ (by simp [h])
  let x := a.scale
  obtain ⟨hx2,_,_,_,_⟩ := f041Physical_atom_caps ha hσ
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hP1 : 1 ≤ P := one_le_pow₀ (by norm_num)
  have hC0 : 0 < C := by dsimp [C]; positivity
  obtain ⟨hq1ne,_,_,hqu,hqz,_,_⟩ := (mem_filter.mp hqT).2
  have hz : 1 ≤ (q.2:ℝ) := hZ1.trans hqz
  have hY : (1/2 : ℝ) ≤ Y := by
    have hq1 : (1:ℝ) ≤ (q.1.natAbs:ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hq1ne)
    linarith only [hq1,hqu]
  let dloss := min (1/4 : ℝ) ((ε/16)/(44*M))
  obtain ⟨hd0,hd1,hfinite⟩ := f041ActualRegularFiniteLoss_rectangular hκ
    (show 0 < ε/16 by positivity)
  have hfiniteq := hfinite a ha hσ j k d R1 R2 S1 S2 i y p₁ t₀ p Y Z η r 1 negativeU
      hj hk hd hR1 hR2 hS1 hS2 hR1c hR2c hS1c hS2c hp hRes hη hη'
      (by decide) hOcc q hqT hβq
  change (regularBase Y₀)^(2*dloss)*((q.2:ℝ)*(Y/(1:ℕ)))^dloss*((q.2:ℝ)*P)^dloss*
      (1+|Real.log Y₀|)^2 ≤ (1+28*M/(ε/16))^2*x^(ε/16) at hfiniteq
  simp only [Nat.cast_one,div_one] at hfiniteq
  have hb : 1 ≤ (regularBase Y₀)^(2*dloss) :=
    Real.one_le_rpow (le_max_left 1 _) (by positivity)
  have hzY : (1/2:ℝ) ≤ (q.2:ℝ)*Y := hY.trans
    (le_mul_of_one_le_left (by linarith) hz)
  have hc : (1/2:ℝ) ≤ ((q.2:ℝ)*Y)^dloss := calc
    _ = (1/2:ℝ)^(1:ℝ) := (Real.rpow_one _).symm
    _ ≤ (1/2:ℝ)^dloss := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
      (hd1.trans (by norm_num))
    _ ≤ _ := Real.rpow_le_rpow (by norm_num) hzY hd0.le
  have hpw : 1 ≤ ((q.2:ℝ)*P)^dloss :=
    Real.one_le_rpow (one_le_mul_of_one_le_of_one_le hz hP1) hd0.le
  have hlogY : (1+|Real.log Y₀|)^2 ≤ (2*(1+28*M/(ε/16))^2)*x^(ε/16) := by
    have hunit := mul_le_mul (mul_le_mul hb hc (by norm_num) (by positivity))
      hpw (by norm_num) (by positivity)
    have hv := (mul_le_mul_of_nonneg_right hunit (sq_nonneg (1+|Real.log Y₀|))).trans hfiniteq
    linarith only [hv]
  have hCc : C ≤ 32*x^3 := by
    obtain ⟨w,hw,hown⟩ := mem_image.mp hp
    have hwpos := (f041W4RectangularImage_geometry a d R1 R2 S2 i ha.1 hR1 hR2 hS2 w hw).2.1
    have hwC := (f041W4RectangularImage_scale_cap ha hσ d R1 R2 S2 i hR1c hR2c hS2c w hw).2
    dsimp only [C]
    rw [← hown]
    exact (show (2:ℝ)^w.2.1.log2 ≤ (w.2.1:ℝ) by
      exact_mod_cast (Nat.le_log2 hwpos.ne').mp (le_refl w.2.1.log2)).trans hwC
  have hPc : P ≤ x^9 := by
    have h := (f041_occupied_commonPoissonBlock_scale p (Real.rpow_nonneg hx0.le η) r hOcc).2
    change P*D/C ≤ x^η at h
    calc
      _ ≤ P*D := le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
      _ ≤ x^η*C := (div_le_iff₀ hC0).mp h
      _ ≤ x*(32*x^3) := mul_le_mul
        (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx1 hη')
        hCc hC0.le hx0.le
      _ ≤ x^9 := by
        have h32 : (32:ℝ) ≤ x^5 := by
          have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hx2 5
          norm_num at h
          exact h
        nlinarith only [mul_le_mul_of_nonneg_right h32 (pow_nonneg hx0.le 4)]
  have hperiod₁ : (1:ℝ) ≤ period r := by
    simp only [period, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    linarith only [show 0 ≤ (2:ℝ)^r by positivity]
  have hperiod : (period r:ℝ) ≤ 5*x^9 := by
    simp only [period, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    change 4*P+1 ≤ _
    linarith only [hPc,hP1]
  have hlogp := Real.log_le_log (zero_lt_one.trans_le hperiod₁) hperiod
  rw [Real.log_mul (by norm_num) (pow_ne_zero _ hx0.ne'), Real.log_pow] at hlogp
  norm_num at hlogp
  have hlogx : Real.log x ≤ x^(ε/32)/(ε/32) := by
    have hh := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx0 (ε/32))
    rw [Real.log_rpow hx0] at hh
    apply (le_div_iff₀ (by positivity : 0 < ε/32)).mpr
    linarith
  have hlogP : (2+Real.log (period r))^2 ≤ (2+Real.log 5+9/(ε/32))^2*x^(ε/16) := by
    have hbig : 1 ≤ x^(ε/32) := Real.one_le_rpow hx1 (by positivity)
    have h5 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
    have hp0 : 0 ≤ Real.log (period r) := Real.log_nonneg hperiod₁
    have hlin : 2+Real.log (period r) ≤ (2+Real.log 5+9/(ε/32))*x^(ε/32) := by
      have hc := mul_le_mul_of_nonneg_left hbig (show 0 ≤ 2+Real.log 5 by linarith)
      have hh := mul_le_mul_of_nonneg_left hlogx (by norm_num : (0:ℝ) ≤ 9)
      calc
        _ ≤ (2+Real.log 5)*x^(ε/32)+9*(x^(ε/32)/(ε/32)) := by linarith only [hlogp,hc,hh]
        _ = _ := by ring
    have hs := pow_le_pow_left₀ (by linarith : 0 ≤ 2+Real.log (period r)) hlin 2
    rw [mul_pow, ← Real.rpow_mul_natCast hx0.le,
      show (ε/32)*((2:ℕ):ℝ) = ε/16 by push_cast; ring] at hs
    exact hs
  let w := testWeight J₀ ell₀
  have htR := pow_le_pow_left₀ hCtest htReg 2
  have htE := pow_le_pow_left₀ hCE htExc 2
  let KR := (2*256^2*1540^2:ℝ)*Creg^2*Greg*(1+28*M/(ε/8))^2
  let KE := 256*Cexc^2*Gexc*(2*(1+28*M/(ε/16))^2)*(2+Real.log 5+9/(ε/32))^2
  have hregPrice : regPrice ≤ KR*x^(ε/4)*w^2 := by
    rw [show regPrice = (2*256^2*1540^2:ℝ)*Ctest^2*((4*KABL*KN)*KM)*
      (1+28*M/(ε/8))^2*x^(ε/8) by simp only [regPrice,x,mul_assoc]]
    calc
      _ ≤ (2*256^2*1540^2:ℝ)*(Creg*w)^2*(Greg*x^(ε/8))*
          (1+28*M/(ε/8))^2*x^(ε/8) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul (mul_le_mul_of_nonneg_left htR (by norm_num)) hmReg
            hReg (by positivity)) (sq_nonneg _)) (Real.rpow_nonneg hx0.le _)
      _ = KR*(x^(ε/8)*x^(ε/8))*w^2 := by dsimp only [KR]; ring
      _ = _ := by rw [← Real.rpow_add hx0, show ε/8+ε/8=ε/4 by ring]
  have hexcPrice : excPrice ≤ KE*x^(ε/4)*w^2 := by
    rw [show excPrice = 256*CE^2*((6*KEA*KEN)*KEM)*(1+|Real.log Y₀|)^2*
      (2+Real.log (period r))^2 by simp only [excPrice,mul_assoc]]
    calc
      _ ≤ 256*(Cexc*w)^2*(Gexc*x^(ε/8))*
          ((2*(1+28*M/(ε/16))^2)*x^(ε/16))*
          ((2+Real.log 5+9/(ε/32))^2*x^(ε/16)) :=
        mul_le_mul (mul_le_mul
          (mul_le_mul (mul_le_mul_of_nonneg_left htE (by norm_num)) hmExc hExc (by positivity))
          hlogY (sq_nonneg _) (by positivity)) hlogP (sq_nonneg _) (by positivity)
      _ = KE*(x^(ε/8)*(x^(ε/16)*x^(ε/16)))*w^2 := by dsimp only [KE]; ring
      _ = _ := by rw [← Real.rpow_add hx0, ← Real.rpow_add hx0, show ε/8+(ε/16+ε/16)=ε/4 by ring]
  have hY0 : 0 ≤ Y := by linarith
  have hZ0 : 0 ≤ Z := by linarith
  have hOrd : 0 ≤ ordinary24 A Y P Z T₀ (7/32) ν := by
    unfold ordinary24
    have hL : 0 ≤ Y/(ν:ℝ) := div_nonneg hY0 (Nat.cast_nonneg _)
    have hT : 0 ≤ T₀ := by dsimp only [T₀,A,P,C]; positivity
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (by dsimp [A]; positivity) _)
      (add_nonneg (add_nonneg hL hZ0) hT)) (add_nonneg (add_nonneg (by positivity) hZ0) hT)
  have hQ : 0 ≤ Q := by
    dsimp only [Q]
    have hP₀ : 0 ≤ P₀ := by dsimp only [P₀,A,P,C]; positivity
    have hImprove : 0 ≤ improve := by dsimp only [improve,P,C]; positivity
    exact mul_nonneg hP₀ (add_nonneg hOrd hImprove)
  calc
    _ ≤ (2*(KR*x^(ε/4)*w^2+KE*x^(ε/4)*w^2))*Q*Bsq :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add hregPrice hexcPrice) (by norm_num)) hQ) hmass0
    _ = _ := by dsimp only [K,KR,KE,w,x]; ring

end
end ImbalancedChen.Part3.M001
