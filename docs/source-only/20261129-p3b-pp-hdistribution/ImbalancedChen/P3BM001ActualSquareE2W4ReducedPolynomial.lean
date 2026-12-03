import ImbalancedChen.P3BM001ActualSquareE2OwnedNormInsertion
import ImbalancedChen.P3BM001ActualSquareE2W4PacketCardSubpower
import ImbalancedChen.Part3SpectralReturn25
import Batteries.Tactic.OpenPrivate

/-! The frozen `ana:J-reduced` bound on the actual rectangular block.
The input is the literal polynomial of the physical return, with its
original beta masses and all three nonnegative terms. -/
namespace ImbalancedChen.Part3.M001
noncomputable section
open Classical Finset Filter SpectralReturn25
open scoped BigOperators
open private f041Physical_atom_caps from ImbalancedChen.P3BM001ActualSquareE2PhysicalCaps
open private source_output_bounds from ImbalancedChen.Part3LichtmanSignedDifferenceMultiplicity

private theorem exceptional_reduced {Y C D Z C0 D0 Z0 l : ℝ}
    (hY : 0 ≤ Y) (hC : 0 ≤ C) (hD : 0 ≤ D) (hZ : 0 ≤ Z)
    (hC0 : 0 ≤ C0) (hD0 : 0 ≤ D0) (hZ0 : 0 ≤ Z0) (hl : 1 ≤ l)
    (hc : C ≤ l*C0) (hd : D ≤ l*D0) (hz : Z ≤ l*Z0)
    (hsum : Y+Z ≤ 2*l*Z0) (hCD : C+D*Z ≤ 2*l^2*(D0*Z0)) :
    P3ZExceptionalSpectralPolynomial.exceptionalPolynomial Y C D Z (7/32) ≤
      4*l^5*(C0^(1+2*(7/32:ℝ))*D0*Z0^(2-2*(7/32:ℝ))) := by
  let t : ℝ := 7/32
  have hl0 : 0 ≤ l := zero_le_one.trans hl
  have ht : 0 ≤ t := by norm_num [t]
  have ht1 : 0 ≤ 1-t := by norm_num [t]
  have ht2 : 0 ≤ 1-2*t := by norm_num [t]
  have hsqrt : Real.sqrt Z ≤ l*Real.sqrt Z0 := by
    calc
      _ ≤ Real.sqrt (l^2*Z0) := Real.sqrt_le_sqrt (hz.trans (by
        gcongr
        nlinarith only [mul_nonneg hl0 (sub_nonneg.mpr hl)]))
      _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hl0]
  have hbase : C*D*Real.sqrt Z ≤ l^3*(C0*D0*Real.sqrt Z0) := by
    calc
      _ ≤ (l*C0)*(l*D0)*(l*Real.sqrt Z0) := by gcongr
      _ = _ := by ring
  have h2a : (2:ℝ)^(1-t) ≤ 2 := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : 1 ≤ (2:ℝ)) (by linarith : 1-t ≤ 1))
  have h2b : (2:ℝ)^(1-2*t) ≤ 2 := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : 1 ≤ (2:ℝ)) (by linarith : 1-2*t ≤ 1))
  have h1a : (2*l*Z0)^(1-t) ≤ 2*(l^(1-t)*Z0^(1-t)) := by
    rw [mul_assoc, Real.mul_rpow (by norm_num : 0 ≤ (2:ℝ)) (by positivity),
      Real.mul_rpow hl0 hZ0]
    exact mul_le_mul_of_nonneg_right h2a (by positivity)
  have h1b : (2*l^2*(D0*Z0))^(1-2*t) ≤
      2*(l^(2*(1-2*t))*(D0^(1-2*t)*Z0^(1-2*t))) := by
    rw [mul_assoc, Real.mul_rpow (by norm_num : 0 ≤ (2:ℝ)) (by positivity),
      Real.mul_rpow (sq_nonneg l) (by positivity), Real.mul_rpow hD0 hZ0,
      ← Real.rpow_natCast_mul hl0]
    norm_num only [Nat.cast_ofNat]
    rw [show 1-2*t = (9:ℝ)/16 by norm_num [t]] at h2b
    exact mul_le_mul_of_nonneg_right h2b (by positivity)
  have h1c : (l^3*(C0*D0*Real.sqrt Z0))^(2*t) =
      l^(3*(2*t))*(C0^(2*t)*D0^(2*t)*Z0^t) := by
    rw [Real.mul_rpow (by positivity : 0 ≤ l^3) (by positivity), ← Real.rpow_natCast_mul hl0,
      Real.mul_rpow (by positivity : 0 ≤ C0*D0) (Real.sqrt_nonneg _),
      Real.mul_rpow hC0 hD0, Real.sqrt_eq_rpow, ← Real.rpow_mul hZ0]
    norm_num only [Nat.cast_ofNat]
  have hlpos : 0 < l := zero_lt_one.trans_le hl
  have hcomb :
      (l*C0)*(l^(3*(2*t))*(C0^(2*t)*D0^(2*t)*Z0^t))*
        (2*(l^(1-t)*Z0^(1-t)))*(2*(l^(2*(1-2*t))*(D0^(1-2*t)*Z0^(1-2*t)))) =
      4*l^(4+t)*(C0^(1+2*t)*D0*Z0^(2-2*t)) := by
    calc
      _ = 4*(l^((1:ℝ))*l^(3*(2*t))*l^(1-t)*l^(2*(1-2*t)))*
          ((C0^((1:ℝ))*C0^(2*t))*(D0^(2*t)*D0^(1-2*t))*
            (Z0^t*Z0^(1-t)*Z0^(1-2*t))) := by simp only [Real.rpow_one]; ring
      _ = _ := by
        rw [← Real.rpow_add hlpos, ← Real.rpow_add hlpos, ← Real.rpow_add hlpos,
          ← Real.rpow_add' hC0 (by positivity), ← Real.rpow_add' hD0 (by norm_num [t]),
          ← Real.rpow_add' hZ0 (by norm_num [t]),
          ← Real.rpow_add' hZ0 (by norm_num [t])]
        norm_num [t, Real.rpow_one]
  change C*(C*D*Real.sqrt Z)^(2*t)*(Y+Z)^(1-t)*(C+D*Z)^(1-2*t) ≤ _
  calc
    _ ≤ (l*C0)*(l^(3*(2*t))*(C0^(2*t)*D0^(2*t)*Z0^t))*
        (2*(l^(1-t)*Z0^(1-t)))*(2*(l^(2*(1-2*t))*(D0^(1-2*t)*Z0^(1-2*t)))) := by
      have hca := (Real.rpow_le_rpow (by positivity : 0 ≤ C*D*Real.sqrt Z) hbase
        (by positivity : 0 ≤ 2*t)).trans_eq h1c
      have hya := (Real.rpow_le_rpow (add_nonneg hY hZ) hsum ht1).trans h1a
      have hcb := (Real.rpow_le_rpow (by positivity : 0 ≤ C+D*Z) hCD ht2).trans h1b
      gcongr
    _ = 4*l^(4+t)*(C0^(1+2*t)*D0*Z0^(2-2*t)) := hcomb
    _ ≤ _ := by
      have hp : l^(4+t) ≤ l^5 := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hl (by norm_num [t])
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by norm_num)) (by positivity)

set_option maxHeartbeats 1600000 in
theorem f041ActualBeta_rectangular_reduced_return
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
      let S := (2:ℕ)^u1.1
      let R := (2:ℕ)^u1.2
      let A : ℝ := a.residue.natAbs
      let T := f041SignedDyadicBetaCarrier a k S i y H p Y Z negativeU
      let β := f041ActualBeta a k S i y p1 t H p
      let Bν := fun ν => Real.sqrt (∑ q ∈ f041CoprimePacketFibre a T ν, ‖β q‖^2)
      let Ball := Real.sqrt (∑ q ∈ T, ‖β q‖^2)
      let D0 := a.U*R
      let C0 := D0*S
      let Y0 := a.U*(R:ℝ)^2*(S:ℝ)^3/a.V
      let Z0 := (S:ℝ)^2
      eq25Cost A Y (2^p.2.1) (2^p.1) Z (7/32) (f041CoprimePacketIndices a T) Bν Ball ≤
        (K*a.scale^epsilon)*((f041H0 a R S*S)^2*(a.U/a.Q1))*
          (A^(7/32:ℝ)*(C0*D0*Z0+A*Y0)*Z0 +
            C0^(1+2*(7/32:ℝ))*D0*Z0^(2-2*(7/32:ℝ)) + D0^2*Y0*Z0) := by
  let e := epsilon/10
  let M := kappa+100
  have he0 : 0 < e := by dsimp [e]; positivity
  obtain ⟨Kn,hKn,xn,hxn,hnorm⟩ := f041ActualBeta_rectangular_normInsertion he0 hσ
  obtain ⟨xh,hxh,hcut⟩ := f041W2RoughSlice_cutoff_scaleSubstitution he0
  obtain ⟨Kc,hKc,hcard⟩ := f041ActualCoprimePacketIndices_subpower (M := M)
    (by dsimp [M]; linarith) he0
  obtain ⟨xg,hxg⟩ := ((tendsto_rpow_atTop (show 0 < 8*sigma by positivity)).eventually_ge_atTop
    (8:ℝ)).exists_forall_of_atTop
  refine ⟨16*(128:ℝ)^5*(Kc+1)*Kn,max xn (max xh xg),by positivity,
    hxn.trans_le (le_max_left _ _),?_⟩
  intro B c0 a ha j k d w sep b1 b2 i y t p1 p2 u1 u2 p Y Z negativeU
    hd hw hLam hSlice hp hRes hY hZ hlarge H S R A T β Bν Ball D0 C0 Y0 Z0
  let x := a.scale
  let C : ℝ := 2^p.2.1
  let D : ℝ := 2^p.1
  let F : ℝ := 2^p.2.2
  let E := f041CoprimePacketIndices a T
  let θ : ℝ := 7/32
  let H0 := f041H0 a R S
  have hU : 0 < a.U := zero_lt_one.trans_le ha.1
  have hV : 0 < a.V := zero_lt_one.trans_le ha.2.1
  have hQ : 0 < a.Q1 := zero_lt_one.trans_le ha.2.2.1
  obtain ⟨hx,hS,hH,hSc,hHc,hFc,_⟩ := f041Rectangular_physicalCaps ha hσ hd hw hLam hSlice hp
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hx2 : 2 ≤ x := (f041Physical_atom_caps ha hσ).1
  have hSn : 1 ≤ (S:ℝ) := by exact_mod_cast hS
  have hR0 : 0 < (R:ℝ) := by dsimp [R]; positivity
  have hA : 0 ≤ A := Nat.cast_nonneg _
  have hC : 0 < C := by dsimp [C]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hF : 0 < F := by dsimp [F]; positivity
  have hD0 : 0 < D0 := mul_pos hU hR0
  have hC0 : 0 < C0 := by dsimp [C0]; positivity
  have hY0 : 0 < Y0 := by dsimp [Y0]; positivity
  have hZ0 : 0 < Z0 := by dsimp [Z0]; positivity
  have hH0 : 0 < H0 := by dsimp [H0,f041H0]; positivity
  have ht0 : 0 ≤ θ := by norm_num [θ]
  have ht1 : θ ≤ 1 := by norm_num [θ]
  have hHsub : H ≤ x^e*H0 :=
    (hcut ha hd hw hLam ((le_max_left xh xg).trans ((le_max_right xn _).trans hlarge)) hSlice).1
  have ⟨hDc,hCc,hFcap⟩ := f041RectangularOccupiedW4_caps ha d R (2^u2.2)
    (2^u2.1) i (dyadicCarrier_pos hd) (by dsimp [R]; positivity) (by positivity)
    (by positivity) p hp
  have hnormal (ν : ℕ) (hν : 0 < ν) :=
    hnorm ha p ν hd hw hLam hSlice hp hν ((le_max_left xn _).trans hlarge)
  let mass := Kn*x^e*(H*(S:ℝ))^2*F
  have hm : 0 ≤ mass := by dsimp [mass]; positivity
  have hBν (ν : ℕ) (hν : 0 < ν) : (Bν ν)^2 ≤ mass/(ν:ℝ) := by
    dsimp only [Bν]
    rw [Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
    refine (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)).trans (hnormal ν hν)
    intro q hq
    have h := mem_filter.mp hq
    have hq' := mem_filter.mp (f041SignedDyadicBetaCarrier_subset a k S i y H p Y Z negativeU h.1)
    exact mem_filter.mpr ⟨hq'.1,hq'.2,Int.natCast_dvd.mpr h.2.1⟩
  have hBall : Ball^2 ≤ mass := by
    dsimp only [Ball]
    rw [Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
    have h := hnormal 1 Nat.one_pos
    rw [Nat.cast_one,div_one] at h
    refine (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)).trans h
    intro q hq
    have hq' := mem_filter.mp (f041SignedDyadicBetaCarrier_subset a k S i y H p Y Z negativeU hq)
    exact mem_filter.mpr ⟨hq'.1,hq'.2,by simp⟩
  have hC01 : C0 ≤ D0*Z0 := by
    dsimp only [C0,Z0]
    gcongr
    nlinarith only [mul_nonneg (show 0 ≤ (S:ℝ) by positivity) (sub_nonneg.mpr hSn)]
  have hxp : 1 ≤ x^e := Real.one_le_rpow hx he0.le
  have hY0le : Y0 ≤ Z0 := by
    obtain ⟨q,hq,_,_,_,_⟩ := f041W2RoughSlice_nonzero_factors hSlice
    obtain ⟨hs,hr⟩ := mem_product.mp hq
    obtain ⟨hrc,hsc⟩ := f041OccupiedRoughBlock_cap a R S
      ⟨q.2,by simpa only [R,dyadicCarrier,pow_succ,Nat.mul_comm] using hr⟩
      ⟨q.1,by simpa only [S,dyadicCarrier,pow_succ,Nat.mul_comm] using hs⟩
    have hg : a.U^2*(R:ℝ)^2*(S:ℝ) ≤ 8*x^(1-8*sigma) := by
      calc
        _ ≤ a.U^2*(2*a.Q3)^2*(2*a.Q2) := by gcongr
        _ = 8*(a.U^2*a.Q2*a.Q3^2) := by ring
        _ ≤ _ := by gcongr; exact ha.2.2.2.2.2.2.2.2.2.1.le
    have hg' : 8 ≤ x^(8*sigma) :=
      hxg x ((le_max_right xh xg).trans ((le_max_right xn _).trans hlarge))
    have hg'' : 8*x^(1-8*sigma) ≤ x := by
      calc
        _ ≤ x^(8*sigma)*x^(1-8*sigma) := by gcongr
        _ = _ := by rw [← Real.rpow_add hx0,show 8*sigma+(1-8*sigma) = 1 by ring,Real.rpow_one]
    have h : a.U*(R:ℝ)^2*(S:ℝ) ≤ a.V := by
      have hh : (a.U*(R:ℝ)^2*(S:ℝ))*a.U ≤ a.V*a.U := by
        calc
          _ = a.U^2*(R:ℝ)^2*(S:ℝ) := by ring
          _ ≤ x := hg.trans hg''
          _ = a.V*a.U := by change a.U*a.V = _; ring
      exact (mul_le_mul_iff_left₀ hU).mp hh
    apply (div_le_iff₀ hV).2
    calc
      a.U*(R:ℝ)^2*(S:ℝ)^3 = (a.U*(R:ℝ)^2*S)*(S:ℝ)^2 := by ring
      _ ≤ a.V*(S:ℝ)^2 := by gcongr
      _ = Z0*a.V := by ring
  by_cases hact : ∃ q ∈ T, β q ≠ 0
  · obtain ⟨q,hq,hβ⟩ := hact
    have hqInfo := (mem_filter.mp hq).2
    change f041ActualBeta a k S i y p1 t H p q ≠ 0 at hβ
    rw [f041ActualBeta_eq_active] at hβ
    obtain ⟨v,hv,_⟩ := exists_ne_zero_of_sum_ne_zero hβ
    have hv' := mem_filter.mp hv
    have hGate := (mem_filter.mp hv'.1).2.1
    have hAbs : (1:ℤ) ≤ |f041W4H H v.1| := by
      have hn := abs_pos.mpr hGate.2.1
      omega
    have hH1 : 1 ≤ H := (show (1:ℝ) ≤ |(f041W4H H v.1:ℝ)| by exact_mod_cast hAbs).trans hGate.2.2
    have hSource := f041BetaPositiveTuple_mem a k S i y H p v hv'.1
      (by rw [hv'.2]; exact hqInfo.1)
    have hb := source_output_bounds hSn hH1 (show 1 ≤ F by dsimp [F]; exact one_le_pow₀ (by norm_num)) hSource
    rw [f041BetaPositiveTuple_output,hv'.2] at hb
    have hy : Y ≤ 8*F*H*S := hqInfo.2.2.1.trans hb.2.2.2.le
    have hz : Z ≤ 4*Z0 := hqInfo.2.2.2.2.1.trans hb.2.2.1.le
    have hAc : A ≤ x^M := ha.2.2.2.2.2.2.2.1.trans
      (Real.rpow_le_rpow_of_exponent_le hx (by dsimp [M]; linarith))
    have h2Y : 2*Y ≤ x^M := by
      have h32 : x^(32:ℝ) = x^32 := by rw [← Real.rpow_natCast]; norm_num
      calc
        _ ≤ 2*(8*F*H*S) := by gcongr
        _ = 16*(F*H*(S:ℝ)) := by ring
        _ ≤ 16*(x^32)^3 := by
          change F ≤ x^(32:ℝ) at hFc
          change H ≤ x^(32:ℝ) at hHc
          change (S:ℝ) ≤ x^(32:ℝ) at hSc
          rw [h32] at hFc hHc hSc
          rw [pow_succ, pow_two]
          gcongr
        _ ≤ x^100 := by
          have h16 : (16:ℝ) ≤ x^4 := by
            have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hx2 4
            norm_num at hh
            exact hh
          calc
            _ ≤ x^4*(x^32)^3 := by gcongr
            _ = _ := by ring
        _ ≤ _ := by rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hx (by dsimp [M]; norm_num; linarith)
    have hE : (E.card:ℝ) ≤ Kc*x^e :=
      hcard a k S i y H p Y Z negativeU hx hRes hAc h2Y
    let l := 128*x^e
    have hl : 1 ≤ l := by dsimp [l]; linarith
    have hl0 : 0 ≤ l := zero_le_one.trans hl
    have hl2 : l ≤ l^2 := by nlinarith only [mul_nonneg hl0 (sub_nonneg.mpr hl)]
    have hl4 : l^4 ≤ l^5 := by nlinarith only [mul_nonneg (show 0 ≤ l^4 by positivity) (sub_nonneg.mpr hl)]
    have hl2' : l^2 ≤ l^5 := by
      calc
        _ = l^(2:ℝ) := by rw [← Real.rpow_natCast]; norm_num
        _ ≤ l^(5:ℝ) := Real.rpow_le_rpow_of_exponent_le hl (by norm_num)
        _ = _ := by rw [← Real.rpow_natCast]; norm_num
    have hc : C ≤ l*C0 := by
      have hcmp := (f041W2RoughSlice_product_scales_comparable ha hSlice).2
      norm_num only [Nat.cast_pow,Nat.cast_ofNat] at hCc
      have hcap : C ≤ 128*C0 := by
        calc
          _ ≤ 8*a.U*(2:ℝ)^u2.2*(2:ℝ)^u2.1 := hCc
          _ = (8*a.U)*((2:ℝ)^u2.2*(2:ℝ)^u2.1) := by ring
          _ ≤ (8*a.U)*(16*(2:ℝ)^u1.2*(2:ℝ)^u1.1) := by gcongr
          _ = _ := by dsimp [C0,D0,R,S]; push_cast; ring
      exact hcap.trans (mul_le_mul_of_nonneg_right (by dsimp [l]; linarith) hC0.le)
    have hd0 : D ≤ l*D0 := by
      exact hDc.trans (by dsimp only [D0]; calc
        4*a.U*R = 4*(a.U*R) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp [l]; linarith) hD0.le)
    have hz0 : Z ≤ l*Z0 := hz.trans (mul_le_mul_of_nonneg_right (by dsimp [l]; linarith) hZ0.le)
    have hy0 : Y ≤ l*Y0 := by
      calc
        _ ≤ 8*F*H*S := hy
        _ ≤ 8*(4*a.U/a.Q1)*(x^e*H0)*S := by gcongr
        _ = (32*x^e)*Y0 := by dsimp [H0,f041H0,Y0]; field_simp; ring
        _ ≤ _ := by dsimp only [l]; gcongr; nlinarith only [(Real.rpow_pos_of_pos hx0 e).le]
    have hsum : Y+Z ≤ 2*l*Z0 := by
      have hh := (add_le_add (hy0.trans (mul_le_mul_of_nonneg_left hY0le hl0)) hz0)
      linarith
    have hCD : C+D*Z ≤ 2*l^2*(D0*Z0) := by
      calc
        _ ≤ l*C0 + (l*D0)*(l*Z0) := by gcongr
        _ ≤ l^2*(D0*Z0)+(l*D0)*(l*Z0) := by gcongr
        _ = _ := by ring
    let O := A^θ*(C0*D0*Z0^2+A*Y0*Z0)
    let X := C0^(1+2*θ)*D0*Z0^(2-2*θ)
    let V := D0^2*Y0*Z0
    have hO : 0 ≤ O := by dsimp [O]; positivity
    have hX : 0 ≤ X := by dsimp [X]; positivity
    have hV0 : 0 ≤ V := by dsimp [V]; positivity
    have hsingle (ν : ℕ) (hν : ν ∈ E) :
        ordinary25 A Y C D Z θ ν * (Bν ν)^2 ≤ 4*l^5*mass*O := by
      obtain ⟨hq',hq'T,hdiv⟩ := mem_biUnion.mp (mem_filter.mp hν).1
      have hνn := Nat.pos_of_mem_divisors hdiv
      have hν1 : 1 ≤ (ν:ℝ) := by exact_mod_cast hνn
      have hνθ : (ν:ℝ)^θ ≤ ν := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hν1 ht1
      have hνmass : (ν:ℝ)^θ*(Bν ν)^2 ≤ mass := by
        calc
          _ ≤ (ν:ℝ)*(mass/(ν:ℝ)) := mul_le_mul hνθ (hBν ν hνn) (sq_nonneg _) (by positivity)
          _ = _ := by field_simp
      have hL : Y/(ν:ℝ)+Z ≤ 2*l*Z0 := (add_le_add (div_le_self hY.le hν1) (le_refl Z)).trans hsum
      have hr : C*(Y/(ν:ℝ)+Z)*(C+D*Z)+A*Y*Z ≤
          4*l^5*(C0*D0*Z0^2+A*Y0*Z0) := by
        calc
          _ ≤ (l*C0)*(2*l*Z0)*(2*l^2*(D0*Z0))+A*(l*Y0)*(l*Z0) := by gcongr
          _ = 4*l^4*(C0*D0*Z0^2)+l^2*(A*Y0*Z0) := by ring
          _ ≤ 4*l^5*(C0*D0*Z0^2)+4*l^5*(A*Y0*Z0) := by
            have h₄ : l^2 ≤ 4*l^5 := by linarith only [hl2',show 0 ≤ l^5 by positivity]
            gcongr
          _ = _ := by ring
      unfold ordinary25
      rw [Real.mul_rpow hA (Nat.cast_nonneg _)]
      calc
        _ = (ν:ℝ)^θ*(Bν ν)^2 *
            (A^θ*(C*(Y/(ν:ℝ)+Z)*(C+D*Z)+A*Y*Z)) := by ring
        _ ≤ mass*(A^θ*(4*l^5*(C0*D0*Z0^2+A*Y0*Z0))) := by gcongr
        _ = _ := by dsimp [O]; ring
    have hOrd : (∑ ν ∈ E, ordinary25 A Y C D Z θ ν*(Bν ν)^2) ≤
        (Kc*x^e)*(4*l^5*mass*O) := by
      calc
        _ ≤ ∑ ν ∈ E, (4*l^5*mass*O) := sum_le_sum hsingle
        _ = (E.card:ℝ)*(4*l^5*mass*O) := by rw [sum_const,nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right hE (by positivity)
    have hExc : P3ZExceptionalSpectralPolynomial.exceptionalPolynomial Y C D Z θ ≤ 4*l^5*X :=
      exceptional_reduced hY.le hC.le hD.le hZ.le hC0.le hD0.le hZ0.le hl hc hd0 hz0 hsum hCD
    have hZero : D^2*Y*Z ≤ 4*l^5*V := by
      calc
        _ ≤ (l*D0)^2*(l*Y0)*(l*Z0) := by gcongr
        _ = l^4*V := by dsimp [V]; ring
        _ ≤ _ := by gcongr; linarith only [hl4,show 0 ≤ l^5 by positivity]
    have hlast := (mul_le_mul (add_le_add hExc hZero) hBall (sq_nonneg _) (by positivity))
    have hmass : mass ≤ 4*Kn*x^(3*e)*((H0*S)^2*(a.U/a.Q1)) := by
      calc
        _ ≤ Kn*x^e*((x^e*H0)*(S:ℝ))^2*(4*a.U/a.Q1) := by dsimp only [mass]; gcongr
        _ = 4*Kn*(x^e*x^e*x^e)*((H0*S)^2*(a.U/a.Q1)) := by ring
        _ = _ := by rw [← Real.rpow_add hx0,← Real.rpow_add hx0,show e+e+e=3*e by ring]
    have htotal :
        (∑ ν ∈ E, ordinary25 A Y C D Z θ ν*(Bν ν)^2) +
          (P3ZExceptionalSpectralPolynomial.exceptionalPolynomial Y C D Z θ+D^2*Y*Z)*Ball^2 ≤
          4*l^5*((Kc+1)*x^e)*mass*(O+X+V) := by
      refine (add_le_add hOrd hlast).trans ?_
      have hfac : 1 ≤ (Kc+1)*x^e := one_le_mul_of_one_le_of_one_le (by linarith) hxp
      have hfac' : Kc*x^e ≤ (Kc+1)*x^e := by gcongr; linarith
      calc
        _ ≤ ((Kc+1)*x^e)*(4*l^5*mass*O) +
            ((Kc+1)*x^e)*((4*l^5*X+4*l^5*V)*mass) := by
          refine add_le_add (mul_le_mul_of_nonneg_right hfac' (by positivity)) ?_
          exact le_mul_of_one_le_left (by positivity) hfac
        _ = _ := by ring
    unfold eq25Cost
    refine htotal.trans ?_
    have htarget :
        4*l^5*((Kc+1)*x^e)*(4*Kn*x^(3*e)*((H0*S)^2*(a.U/a.Q1)))*(O+X+V) ≤
          (16*(128:ℝ)^5*(Kc+1)*Kn*x^epsilon)*((H0*S)^2*(a.U/a.Q1))*(O+X+V) := by
      dsimp only [l]
      calc
        _ = (16*(128:ℝ)^5*(Kc+1)*Kn*((x^e)^5*x^e*x^(3*e)))*
              ((H0*S)^2*(a.U/a.Q1))*(O+X+V) := by ring
        _ ≤ _ := by
          rw [← Real.rpow_mul_natCast hx0.le,← Real.rpow_add hx0,← Real.rpow_add hx0]
          gcongr
          norm_num [e]
          linarith
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hmass (by positivity)) (by positivity : 0 ≤ O+X+V)).trans ?_
    have hOs : O = A^θ*(C0*D0*Z0+A*Y0)*Z0 := by dsimp only [O]; ring
    simpa only [hOs,X,V,θ,H0,x] using htarget
  · have hzero (q : F041BetaKey) (hq : q ∈ T) : β q = 0 := by
      by_contra h
      exact hact ⟨q,hq,h⟩
    have ht : (∑ q ∈ T, ‖β q‖^2) = 0 := sum_eq_zero fun q hq => by rw [hzero q hq]; simp
    have hν (ν : ℕ) : (∑ q ∈ f041CoprimePacketFibre a T ν, ‖β q‖^2) = 0 :=
      sum_eq_zero fun q hq => by rw [hzero q (mem_filter.mp hq).1]; simp
    simp only [eq25Cost,Bν,Ball,ht,hν,Real.sqrt_zero,zero_pow (by decide : (2:ℕ) ≠ 0),
      mul_zero,sum_const_zero,add_zero]
    positivity

end
end ImbalancedChen.Part3.M001
