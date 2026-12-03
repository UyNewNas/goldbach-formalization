import ImbalancedChen.Part3ExceptionalWeightGeometry
import ImbalancedChen.Part3SpectralReturn25
import ImbalancedChen.P3BM001ActualSquareE2W4PacketMass
import ImbalancedChen.P3BM001ActualSquareE2W4PoissonDyadic
import ImbalancedChen.Part3NativePeriod64Reconstruction

/-! F041, the exceptional part of ana:spectral-polynomial.
The original signed beta fibres and common Poisson interval are used.
The cited exceptional spectral family, Bessel bound, weighted fixed-level
A estimate after ABL transfer, and full-interval J estimate are explicit
inputs. No classical spectral theorem or geometric trace identity is
proved or silently postulated here. -/
namespace ImbalancedChen.Part3.M001
noncomputable section
open Classical Finset
open ExceptionalWeightGeometry ExceptionalWeightExtension
open CommonIntervalFourier ActualIntervalGeometricSumSourceOnly SpectralReturn25
open P3NativePeriod64SamplingSourceOnly (D4)
open scoped BigOperators ComplexConjugate
local notation "θ" => ((7 : ℝ)/32)
local notation "phase" => P3Period64NativeReconstructionSourceOnly.e

private theorem exceptional_weight_split
    {X X₀ t : ℝ} (hX : 0 ≤ X) (hX₀ : 1 ≤ X₀) (ht : 0 ≤ t) :
    ((1+X)^t)^2 ≤ X₀^t * ((1+X/Real.sqrt X₀)^2)^t := by
  have hX₀p : 0 < X₀ := zero_lt_one.trans_le hX₀
  have hs : 1 ≤ Real.sqrt X₀ := (Real.le_sqrt (by norm_num) hX₀p.le).mpr (by simpa using hX₀)
  have hs0 : 0 < Real.sqrt X₀ := zero_lt_one.trans_le hs
  have h : 1+X ≤ Real.sqrt X₀*(1+X/Real.sqrt X₀) := by
    rw [mul_add, mul_one, mul_div_cancel₀ _ hs0.ne']
    linarith
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 1+X) h 2
  rw [mul_pow,Real.sq_sqrt hX₀p.le] at hsq
  have hpow := Real.rpow_le_rpow (sq_nonneg (1+X)) hsq ht
  rw [Real.mul_rpow hX₀p.le (sq_nonneg _), ← Real.rpow_natCast_mul (by positivity : 0 ≤ 1+X)] at hpow
  rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ 1+X)]
  norm_num only [Nat.cast_ofNat] at hpow ⊢
  rw [mul_comm t (2:ℝ)]
  exact hpow

private theorem exceptional_J_factor {A P Y Z C : ℝ} {ν : ℕ}
    (hA : 0 < A) (hP : 1 ≤ P) (hY : 0 < Y) (hZ : 0 < Z)
    (hC : 0 < C) (hν : 0 < ν) :
    let L := Y/(ν:ℝ)
    let W := spectralWeight A P Y Z C L
    let R := C^2*Z/(16*Real.pi^2*A*(ν:ℝ)*(L+Z)*(P+Z)^2)
    1+(P*W/(P+Z)^2)^θ ≤ 8*(1+R^θ) := by
  intro L W R
  have hPp : 0 < P := zero_lt_one.trans_le hP
  have hνp : 0 < (ν:ℝ) := Nat.cast_pos.mpr hν
  have hL : 0 < L := div_pos hY hνp
  have hscale := actual_spectralScale_pos hA hPp hY hZ hC
  have hW : 0 < W := weight_pos (div_nonneg (by norm_num) hscale.le) hZ hL
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hTh : 0 < threshold P Z := threshold_pos hPp
  have hTh1 : 1 ≤ threshold P Z := hP.trans (le_max_left _ _)
  have hprod : P*W/(P+Z)^2 = W/comparisonThreshold P Z := by
    unfold comparisonThreshold
    field_simp
  have hRatio : P*W/(P+Z)^2 ≤ 2+8*R := by
    rw [hprod]
    have hi := inverse_scale_ratio_divisor hA hPp hY hνp hZ hC
    have h' : W/threshold P Z ≤ 2/threshold P Z+8*R := by
      change weight (1/spectralScale A P Y Z C) Z L / threshold P Z ≤ _
      have g := weight_ratio_le (X := 1/spectralScale A P Y Z C) hPp hZ hL
      rw [hi] at g
      exact g
    calc
      _ ≤ W/threshold P Z := div_le_div_of_nonneg_left hW.le hTh (threshold_le_comparison hPp hZ)
      _ ≤ _ := h'.trans (add_le_add (div_le_self (by norm_num) hTh1) le_rfl)
  calc
    _ ≤ 1+(2+8*R)^θ :=
      add_le_add le_rfl (Real.rpow_le_rpow (by positivity) hRatio (by norm_num))
    _ ≤ 1+((2:ℝ)^θ+(8*R)^θ) :=
      add_le_add le_rfl (Real.rpow_add_le_add_rpow (by norm_num) (by positivity) (by norm_num) (by norm_num))
    _ ≤ _ := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 8) hR]
      have h2 := Real.rpow_le_self_of_one_le (show (1:ℝ) ≤ 2 by norm_num) (show θ ≤ 1 by norm_num)
      have h8 := Real.rpow_le_self_of_one_le (show (1:ℝ) ≤ 8 by norm_num) (show θ ≤ 1 by norm_num)
      nlinarith only [h2,mul_le_mul_of_nonneg_right h8 (Real.rpow_nonneg hR θ)]

private theorem exceptional_poly_pay {A P Y Z C : ℝ} {ν : ℕ}
    (hA : 0 < A) (hP : 0 < P) (hY : 0 < Y) (hZ : 0 < Z)
    (hC : 0 < C) (hν : 0 < ν) :
    let L := Y/(ν:ℝ)
    let Y₀ := spectralScale A P Y Z C
    let T₀ := A*P*Y/C^2
    let P₀ := P*C^4*Z/(A*P*Y+C^2*Z)
    let R := C^2*Z/(16*Real.pi^2*A*(ν:ℝ)*(L+Z)*(P+Z)^2)
    C^2*Z/(1+Y₀)^2 * (A*(ν:ℝ))^θ*(1+L/Z)*P*(P+Z)*(1+R^θ) ≤
      P₀*(ordinary24 A Y P Z T₀ θ ν+
        (C^2*Z)^θ*(Y+Z)^(1-θ)*(P+Z)^(1-2*θ)) := by
  intro L Y₀ T₀ P₀ R
  have hνp : 0 < (ν:ℝ) := Nat.cast_pos.mpr hν
  have hν1 : 1 ≤ (ν:ℝ) := by exact_mod_cast hν
  have hL : 0 < L := div_pos hY hνp
  have hLY : L ≤ Y := div_le_self hY.le hν1
  have hY₀ := actual_spectralScale_pos hA hP hY hZ hC
  have hT : 0 ≤ T₀ := by dsimp [T₀]; positivity
  have hP₀ : 0 ≤ P₀ := by dsimp [P₀]; positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hLZ := add_pos hL hZ
  have hPZ := add_pos hP hZ
  have hpi : (1:ℝ) ≤ 16*Real.pi^2 := by nlinarith [Real.pi_gt_three,sq_nonneg (Real.pi-3)]
  have hsq : Z*Y₀^2 = 16*Real.pi^2*T₀ := by
    dsimp only [Y₀,T₀]
    rw [spectralScale_sq hA hP hY hZ hC]
    field_simp
  have hDen : Z+T₀ ≤ Z*(1+Y₀)^2 := by
    nlinarith only [hsq,mul_le_mul_of_nonneg_right hpi hT,mul_nonneg hZ.le hY₀.le]
  have hPref : C^2*P/(1+Y₀)^2 ≤ P₀ := by
    have hid : P₀ = C^2*P*Z/(Z+T₀) := by
      dsimp [P₀,T₀]
      field_simp
      ring
    rw [hid]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hDen (show 0 ≤ C^2*P by positivity)]
  let R₀ := C^2*Z/((L+Z)*(P+Z)^2)
  have hR₀ : 0 ≤ R₀ := by dsimp [R₀]; positivity
  have hCancel : (A*(ν:ℝ))^θ*R^θ ≤ R₀^θ := by
    rw [show (A*(ν:ℝ))^θ*R^θ =
      (C^2*Z/(16*Real.pi^2*(L+Z)*(P+Z)^2))^θ from
      packet_power_cancellation hA hP hνp hL hZ]
    apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpi hLZ.le) (sq_nonneg (P+Z))
    nlinarith only [h]
  have hImproved : (L+Z)*(P+Z)*R₀^θ ≤
      (C^2*Z)^θ*(Y+Z)^(1-θ)*(P+Z)^(1-2*θ) := by
    have hid : (L+Z)*(P+Z)*R₀^θ =
      (C^2*Z)^θ*(L+Z)^(1-θ)*(P+Z)^(1-2*θ) := by
      dsimp only [R₀]
      rw [Real.div_rpow (by positivity) (by positivity),
        Real.mul_rpow hLZ.le (sq_nonneg _),
        ← Real.rpow_natCast_mul hPZ.le]
      have h1 : (L+Z)^(1-θ) = (L+Z)/(L+Z)^θ := by rw [Real.rpow_sub hLZ,Real.rpow_one]
      have h2 : (P+Z)^(1-2*θ) = (P+Z)/(P+Z)^(2*θ) := by rw [Real.rpow_sub hPZ,Real.rpow_one]
      rw [h1,h2]
      norm_num only [Nat.cast_ofNat]
      ring
    rw [hid]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hLZ.le (add_le_add hLY le_rfl) (by norm_num)) (by positivity))
      (by positivity)
  have hOrd : (L+Z)*(P+Z)*(A*(ν:ℝ))^θ ≤ ordinary24 A Y P Z T₀ θ ν := by
    unfold ordinary24
    change _ ≤ (A*(ν:ℝ))^θ*(L+Z+T₀)*(P+Z+T₀)
    calc
      _ ≤ ((L+Z+T₀)*(P+Z+T₀))*(A*(ν:ℝ))^θ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (le_add_of_nonneg_right hT) (le_add_of_nonneg_right hT) hPZ.le (by positivity))
          (by positivity)
      _ = _ := by ring
  have hPoly : (L+Z)*(P+Z)*(A*(ν:ℝ))^θ*(1+R^θ) ≤
      ordinary24 A Y P Z T₀ θ ν+
        (C^2*Z)^θ*(Y+Z)^(1-θ)*(P+Z)^(1-2*θ) := by
    calc
      _ = (L+Z)*(P+Z)*(A*(ν:ℝ))^θ + (L+Z)*(P+Z)*((A*(ν:ℝ))^θ*R^θ) := by ring
      _ ≤ _ := add_le_add hOrd ((mul_le_mul_of_nonneg_left hCancel (by positivity)).trans hImproved)
  calc
    _ = (C^2*P/(1+Y₀)^2)*((L+Z)*(P+Z)*(A*(ν:ℝ))^θ*(1+R^θ)) := by
      field_simp
      ring
    _ ≤ _ := mul_le_mul hPref hPoly (by positivity) hP₀

set_option maxHeartbeats 600000 in
/-- The exceptional Cauchy estimate on the original beta fibre, relative to
the stated classical inputs. A finite family is supplied by the classical
spectral side; this statement makes no assertion of spectral completeness.
In the fixed-level input the original (unreduced) marked row is charged by
the ABL packet cost, not by a fictitious common eigenvalue. -/
theorem f041ActualExceptional_packet_return
    {ι : Type*} [Fintype ι]
    (a : MediumAtom) (k S : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ)
    (p₁ : ℕ × ℕ) (t₀ : ZMod (f041FourierPeriod a)) (H : ℝ)
    (p : F041W4Block) (Y Z X : ℝ) (j ν : ℕ)
    (negativeU negativeM : Bool) (l : D4 → ℤ)
    (ha : a.residue ≠ 0) (hY : 0 < Y) (hZ : 1 ≤ Z) (hν : 0 < ν)
    (level : ι → ℕ) (lambda : ι → ℝ)
    (hlevel : ∀ v, (level v:ℝ) ∈ Set.Icc Z (2*Z))
    (hlam : ∀ v, (975:ℝ)/4096 ≤ lambda v ∧ lambda v < 1/4)
    (Rone : ι → ℤ → ℂ) (Rinf : ι → ℕ → ℂ) (Hspec : ι → ℂ)
    (Ctest KN KM : ℝ) (hCt : 0 ≤ Ctest) (hKN : 0 ≤ KN) (hKM : 0 ≤ KM) :
    let A : ℝ := a.residue.natAbs
    let D : ℝ := 2^p.1
    let C : ℝ := 2^p.2.1
    let P : ℝ := 2^j
    let L := Y/(ν:ℝ)
    let Y₀ := spectralScale A P Y Z C
    let T₀ := A*P*Y/C^2
    let P₀ := P*C^4*Z/(A*P*Y+C^2*Z)
    let X₀ := 1+Z/L
    let _W := spectralWeight A P Y Z C L
    let _R := C^2*Z/(16*Real.pi^2*A*(ν:ℝ)*(L+Z)*(P+Z)^2)
    let T := f041SignedDyadicBetaCarrier a k S i y H p Y Z negativeU
    let E := f041CoprimePacketFibre a T ν
    let β := f041ActualBeta a k S i y p₁ t₀ H p
    let mark (q : F041BetaKey) := if negativeM then -(a.residue*q.1) else a.residue*q.1
    let J := f041CommonPoissonCutoff D C X
    let ω := -(l 1:ℝ)/(64*P)
    let Nrow (v : ι) := ∑ q ∈ E.filter (fun q => q.2=level v),
      β q * phase ((l 2:ℝ)/64*((q.1.natAbs:ℝ)/Y)+(l 3:ℝ)/64*((q.2:ℝ)/Z)) *
        phase (-(mark q:ℝ)/(q.2:ℝ)) * Rone v (mark q)
    let Mrow (v : ι) := ∑ m ∈ commonBlock J j, phaseAt ω m * Rinf v m
    let mass (z : ℕ) := ∑ q ∈ E.filter (fun q => q.2=z), ‖β q‖^2
    let Bsq := ∑ q ∈ E, ‖β q‖^2
    let testFee := Ctest*(1+|Real.log Y₀|)/(1+Y₀)
    (∀ v, ‖Hspec v‖ ≤ testFee*(1+1/Y₀)^(tau (lambda v))) →
    (∀ z ∈ (univ : Finset ι).image level,
      (∑ v ∈ univ.filter (fun v => level v=z), X₀^(tau (lambda v))*‖Nrow v‖^2) ≤
        KN*(A*(ν:ℝ))^θ*(1+L/Z)*mass z) →
    (∀ (lower : Bool) (ρ : ℝ),
      levelEnergy (fullBlock j) ρ (threshold (classicalMScale j) (classicalLevelScale Z lower))
        (fun v => tau (lambda v)) Rinf level (classicalLevelScale Z lower) ≤ KM*P*(P+Z)) →
    ‖((C*Real.sqrt Z:ℝ):ℂ)*(∑ v, Hspec v*Nrow v*conj (Mrow v))‖^2 ≤
      256*Ctest^2*KN*KM*(1+|Real.log Y₀|)^2*(2+Real.log (period j))^2*
        P₀*(ordinary24 A Y P Z T₀ θ ν+
          (C^2*Z)^θ*(Y+Z)^(1-θ)*(P+Z)^(1-2*θ))*Bsq := by
  intro A D C P L Y₀ T₀ P₀ X₀ W R T E β mark J ω Nrow Mrow mass Bsq testFee hH hFixed hFull
  have hA : 0 < A := Nat.cast_pos.mpr (Int.natAbs_pos.mpr ha)
  have hP : 1 ≤ P := one_le_pow₀ (by norm_num)
  have hPp : 0 < P := zero_lt_one.trans_le hP
  have hC : 0 < C := by dsimp [C]; positivity
  have hZp : 0 < Z := zero_lt_one.trans_le hZ
  have hνp : 0 < (ν:ℝ) := Nat.cast_pos.mpr hν
  have hL : 0 < L := div_pos hY hνp
  have hY₀ : 0 < Y₀ := actual_spectralScale_pos hA hPp hY hZp hC
  have hX₀ : 1 ≤ X₀ := le_add_of_nonneg_right (div_nonneg hZp.le hL.le)
  have hX₀p : 0 < X₀ := zero_lt_one.trans_le hX₀
  have hW : 0 < W := weight_pos (div_nonneg (by norm_num) hY₀.le) hZp hL
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hFee : 0 ≤ testFee := by dsimp [testFee]; positivity
  have hB : 0 ≤ Bsq := sum_nonneg fun _ _ => sq_nonneg _
  let nEnergy := ∑ v, X₀^(tau (lambda v))*‖Nrow v‖^2
  let mEnergy := ∑ v, W^(tau (lambda v))*‖Mrow v‖^2
  have hn0 : 0 ≤ nEnergy := sum_nonneg fun v _ =>
    mul_nonneg (Real.rpow_nonneg hX₀p.le _) (sq_nonneg _)
  have hm0 : 0 ≤ mEnergy := sum_nonneg fun v _ =>
    mul_nonneg (Real.rpow_nonneg hW.le _) (sq_nonneg _)
  have hN : nEnergy ≤ KN*(A*(ν:ℝ))^θ*(1+L/Z)*Bsq := by
    let lev := (univ : Finset ι).image level
    have hmap : ∀ v ∈ (univ : Finset ι), level v ∈ lev :=
      fun v hv => mem_image_of_mem _ hv
    have hsum : (∑ z ∈ lev, mass z) ≤ Bsq := by
      dsimp only [mass,Bsq]
      simp_rw [sum_filter]
      rw [sum_comm]
      apply sum_le_sum
      intro q hq
      by_cases hz : q.2 ∈ lev
      · rw [sum_eq_single_of_mem q.2 hz]
        · simp
        · intro z hz hne
          simp [Ne.symm hne]
      · have hzero (z : ℕ) (hz' : z ∈ lev) :
            (if q.2 = z then ‖β q‖^2 else 0) = 0 := by
          apply if_neg
          intro he
          apply hz
          rwa [he]
        rw [sum_eq_zero hzero]
        exact sq_nonneg _
    calc
      _ = ∑ z ∈ lev, ∑ v ∈ univ.filter (fun v => level v=z),
          X₀^(tau (lambda v))*‖Nrow v‖^2 :=
        (sum_fiberwise_of_maps_to hmap _).symm
      _ ≤ ∑ z ∈ lev, KN*(A*(ν:ℝ))^θ*(1+L/Z)*mass z :=
        sum_le_sum (fun z hz => hFixed z hz)
      _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hsum (by positivity)
  have hM : mEnergy ≤
      256*(2+Real.log (period j))^2*KM*P*(P+Z)*(1+R^θ) := by
    have h := commonBlock_plateau_tauEnergy_le J j ω (KM*P*(P+Z)) hZ hW level hlevel
      lambda (fun v => (hlam v).1) Rinf hFull
    change mEnergy ≤ _ at h
    have hfac := exceptional_J_factor (ν := ν) hA hP hY hZp hC hν
    have h16 : (16:ℝ)^θ ≤ 16 := Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)
    have hfac' : 1+(P*W/(P+Z)^2)^θ ≤ 8*(1+R^θ) := hfac
    refine h.trans ?_
    have hh := mul_le_mul
      (mul_le_mul_of_nonneg_left h16 (sq_nonneg (2+Real.log (period j)))) hfac'
      (by positivity) (by positivity)
    have hhh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh
      (show 0 ≤ KM*P*(P+Z) by positivity)) (show (0:ℝ) ≤ 2 by norm_num)
    calc
      _ ≤ _ := hhh
      _ = _ := by ring
  let f (v : ι) := Real.sqrt (X₀^(tau (lambda v)))*‖Nrow v‖
  let g (v : ι) := Real.sqrt (W^(tau (lambda v)))*‖Mrow v‖
  have hf0 (v : ι) : 0 ≤ f v := by dsimp [f]; positivity
  have hg0 (v : ι) : 0 ≤ g v := by dsimp [g]; positivity
  have hbound (v : ι) : ‖Hspec v*Nrow v*conj (Mrow v)‖ ≤ testFee*(f v*g v) := by
    have ht := tau_nonneg (lambda v)
    have hs := exceptional_weight_split (X := 1/Y₀) (X₀ := X₀)
      (div_nonneg (by norm_num) hY₀.le) hX₀ ht
    change ((1+1/Y₀)^(tau (lambda v)))^2 ≤ X₀^(tau (lambda v))*W^(tau (lambda v)) at hs
    have hp : (1+1/Y₀)^(tau (lambda v)) ≤
        Real.sqrt (X₀^(tau (lambda v)))*Real.sqrt (W^(tau (lambda v))) := by
      rw [← Real.sqrt_mul (by positivity)]
      exact (Real.le_sqrt (by positivity) (by positivity)).mpr hs
    simp only [norm_mul, Complex.norm_conj]
    calc
      _ ≤ (testFee*(1+1/Y₀)^(tau (lambda v)))*‖Nrow v‖*‖Mrow v‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hH v) (norm_nonneg _)) (norm_nonneg _)
      _ ≤ (testFee*(Real.sqrt (X₀^(tau (lambda v)))*Real.sqrt (W^(tau (lambda v)))))*
          ‖Nrow v‖*‖Mrow v‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hFee) (norm_nonneg _)) (norm_nonneg _)
      _ = _ := by dsimp [f,g]; ring
  have hnorm : ‖∑ v, Hspec v*Nrow v*conj (Mrow v)‖ ≤ testFee*(∑ v, f v*g v) := by
    refine (norm_sum_le _ _).trans ?_
    rw [mul_sum]
    exact sum_le_sum fun v _ => hbound v
  have hcs : (∑ v, f v*g v)^2 ≤ nEnergy*mEnergy := by
    have h := sum_mul_sq_le_sq_mul_sq (univ : Finset ι) f g
    have hf : (∑ v, (f v)^2) = nEnergy := by
      dsimp only [f,nEnergy]
      apply sum_congr rfl
      intro v _
      rw [mul_pow, Real.sq_sqrt (Real.rpow_nonneg hX₀p.le _)]
    have hg : (∑ v, (g v)^2) = mEnergy := by
      dsimp only [g,mEnergy]
      apply sum_congr rfl
      intro v _
      rw [mul_pow, Real.sq_sqrt (Real.rpow_nonneg hW.le _)]
    rw [hf,hg] at h
    exact h
  have hspec : ‖∑ v, Hspec v*Nrow v*conj (Mrow v)‖^2 ≤ testFee^2*(nEnergy*mEnergy) := by
    calc
      _ ≤ (testFee*(∑ v, f v*g v))^2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
  have hsq : ‖((C*Real.sqrt Z:ℝ):ℂ)*(∑ v, Hspec v*Nrow v*conj (Mrow v))‖^2 ≤
      C^2*Z*testFee^2*(nEnergy*mEnergy) := by
    rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),mul_pow,Real.sq_sqrt hZp.le]
    nlinarith only [mul_le_mul_of_nonneg_left hspec (show 0 ≤ C^2*Z by positivity)]
  have hPoly := exceptional_poly_pay (ν := ν) hA hPp hY hZp hC hν
  refine hsq.trans ?_
  calc
    _ ≤ C^2*Z*testFee^2*
      ((KN*(A*(ν:ℝ))^θ*(1+L/Z)*Bsq)*
        (256*(2+Real.log (period j))^2*KM*P*(P+Z)*(1+R^θ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hN hM hm0 (by positivity)) (by positivity)
    _ = (256*Ctest^2*KN*KM*(1+|Real.log Y₀|)^2*(2+Real.log (period j))^2*Bsq)*
      (C^2*Z/(1+Y₀)^2*(A*(ν:ℝ))^θ*(1+L/Z)*P*(P+Z)*(1+R^θ)) := by
      dsimp only [testFee]
      rw [div_pow]
      ring
    _ ≤ (256*Ctest^2*KN*KM*(1+|Real.log Y₀|)^2*(2+Real.log (period j))^2*Bsq)*
        (P₀*(ordinary24 A Y P Z T₀ θ ν+
          (C^2*Z)^θ*(Y+Z)^(1-θ)*(P+Z)^(1-2*θ))) :=
      mul_le_mul_of_nonneg_left hPoly (by positivity)
    _ = _ := by ring

end
end ImbalancedChen.Part3.M001
