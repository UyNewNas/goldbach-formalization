import ImbalancedChen.P3BM001ActualSquareE2Return
import ImbalancedChen.P3BM001AuxiliarySWConsumer
import ImbalancedChen.P3BM001ActualSmoothTailLogSaving
import Batteries.Tactic.OpenPrivate

namespace ImbalancedChen.Part3.M001

noncomputable section
open Classical Finset Filter CommonIntervalFourier SpectralReturn25
open scoped BigOperators Topology
open private f041SmoothPairs from ImbalancedChen.P3BM001ActualSquareE2Factors
open private square_payment_log_le_power from ImbalancedChen.P3BM001ActualSquarePayments

private theorem f041DyadicIndexCount {B : ℕ} {σ κ c₀ : ℝ} {a : MediumAtom}
    (ha : MediumAdmissible B σ κ c₀ a) (hσ : 0 < σ) (hlog : 1 ≤ Real.log a.scale) :
    ((dyadicIndexCarrier (actualProductCap a)).card : ℝ) ≤
      (3/Real.log 2+1)*Real.log a.scale := by
  have hx : 1 ≤ a.scale := one_le_mul_of_one_le_of_one_le ha.1 ha.2.1
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h₂' : Real.log 2 ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
  have hQ₂ : 0 ≤ a.Q2 := zero_le_one.trans ha.2.2.2.1
  have hQ₃ : 0 ≤ a.Q3 := zero_le_one.trans ha.2.2.2.2.1
  let m := actualProductCap a
  have hm : 0 < m := by
    change 0 < ⌊2*a.Q2⌋₊ * ⌊2*a.Q3⌋₊
    exact Nat.mul_pos (Nat.floor_pos.mpr (by linarith [ha.2.2.2.1]))
      (Nat.floor_pos.mpr (by linarith [ha.2.2.2.2.1]))
  have hm' : (m:ℝ) ≤ 4*a.scale := by
    have hprod : a.Q2*a.Q3 ≤ a.scale := calc
      _ ≤ a.Q1*(a.Q2*a.Q3) := le_mul_of_one_le_left (by positivity) ha.2.2.1
      _ = a.Q1*a.Q2*a.Q3 := by ring
      _ ≤ a.scale^(1-9*σ) := mediumAdmissible_factorProduct_le_scale_pow a ha
      _ ≤ a.scale := (Real.rpow_le_rpow_of_exponent_le hx (by linarith)).trans_eq (Real.rpow_one _)
    calc
      _ ≤ (2*a.Q2)*(2*a.Q3) := by
        unfold m actualProductCap
        push_cast
        exact mul_le_mul (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity))
          (Nat.cast_nonneg _) (by positivity)
      _ ≤ _ := by linarith
  have hp : (2:ℝ)^m.log2 ≤ 4*a.scale := by
    have he := Nat.pow_log_le_self 2 hm.ne'
    rw [← Nat.log2_eq_log_two] at he
    exact (by exact_mod_cast he : (2:ℝ)^m.log2 ≤ (m:ℝ)).trans hm'
  have h := Real.log_le_log (by positivity) hp
  rw [Real.log_pow, Real.log_mul (by norm_num : (4:ℝ) ≠ 0) (by positivity : a.scale ≠ 0),
    show (4:ℝ) = 2^2 by norm_num, Real.log_pow, Nat.cast_ofNat] at h
  have hcount : (m.log2:ℝ) ≤ (3/Real.log 2)*Real.log a.scale := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ h₂).2
    nlinarith
  rw [dyadicIndexCarrier_card, Nat.cast_add, Nat.cast_one]
  change (m.log2:ℝ)+1 ≤ _
  calc
    _ ≤ (3/Real.log 2)*Real.log a.scale+Real.log a.scale := add_le_add hcount hlog
    _ = _ := by ring

set_option maxHeartbeats 2000000 in
/-- Original Medium endpoint with the actual signed Eq. (25) application as
its remaining spectral input. The Cauchy step uses the original alpha SW
hypothesis and the dyadic and tail sums use the original atom's carriers. -/
theorem f041RestrictedMedium_of_actual_signed_Eq25
    {ι : Type*} (F : ι → MediumAtom) (B C₀ : ℕ) {η σ κ c₀ : ℝ}
    (hη : 0 < η) (hσ : 0 < σ) (hσmax : σ < 1/100) (hκ : 0 ≤ κ)
    (hκmax : κ ≤ σ/100) (hc₀ : 0 < c₀)
    (hAdm : ∀ i, MediumAdmissible B σ κ c₀ (F i)) (hSW : UniformAuxiliarySW F C₀)
    {Kblock xb : ℝ} (hKblock : 0 ≤ Kblock)
    (hSpec : ∀ i : ι, xb ≤ (F i).scale → ∀ j k : ℕ,
      let a := F i
      j ∈ dyadicIndexCarrier (actualProductCap a) →
      k ∈ dyadicIndexCarrier (actualProductCap a) →
      let H := actualSquareE2Cutoff a j k
      let X := a.scale^η
      let P := f041SmoothPairs a
      let O := f041RoughOwnerBank a
    ∀ d ∈ dyadicCarrier j, (∃ w ∈ dyadicCarrier k, actualDispersionLambda a d w ≠ 0) →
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
            (7/32) (f041CoprimePacketIndices a Tuv) Bν Ball
    ) : RestrictedMediumTarget F := by
  intro A hA
  let N := ⌈A⌉₊
  let E := 2^(2*B)-1
  let P := 2*(N+2)+E
  obtain ⟨C, hC, sep, xc, hxc, hCauchy⟩ :=
    exists_fixedCutoff_cauchy_E2_of_uniformAuxiliarySW F B C₀ P σ κ c₀ hσ hc₀ hAdm hSW
  obtain ⟨K, xe, hK, hxe, hE2⟩ := f041ActualSquareE2_return hη hσ hσmax hκ hκmax
  obtain ⟨xp, hp⟩ := eventually_atTop.mp (square_payment_log_le_power P (half_pos hσ))
  obtain ⟨CT, hCT, hTail⟩ := exists_actualSmoothTailSignedError_log_saving B N σ hσ
  obtain ⟨xt, ht⟩ := eventually_atTop.mp hTail
  obtain ⟨xr, hxr, hRestore⟩ := signedError_sub_tail_sub_deleted_sum_norm_le B σ κ (N:ℝ) hσ
  let x₁ := max xc (max xb xe)
  let x₂ := max xp (max xt xr)
  let x₀ := max x₁ x₂
  let R := K*(1+Real.sqrt (1+Real.sqrt Kblock))
  let D := 4*3^E*(R+C)
  let L := 3/Real.log 2+1
  let Cout := 1+CT+L^2*Real.sqrt D
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hCout : 0 < Cout := by dsimp only [Cout]; positivity
  refine ⟨Cout,hCout,x₀,hxc.trans_le ((le_max_left _ _).trans (le_max_left _ _)),?_⟩
  intro i hi
  let a := F i
  let x := a.scale
  let l := Real.log x
  have ha := hAdm i
  have hx₁ : x₁ ≤ x := (le_max_left _ _).trans hi
  have hx₂ : x₂ ≤ x := (le_max_right _ _).trans hi
  have hcx : xc ≤ x := (le_max_left _ _).trans hx₁
  have hbx : xb ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx₁)
  have hex : xe ≤ x := (le_max_right _ _).trans ((le_max_right _ _).trans hx₁)
  have hpx : xp ≤ x := (le_max_left _ _).trans hx₂
  have htx : xt ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx₂)
  have hrx : xr ≤ x := (le_max_right _ _).trans ((le_max_right _ _).trans hx₂)
  have hx1 : 1 < x := hxc.trans_le hcx
  have hx : 0 < x := zero_lt_one.trans hx1
  have hl : 1 ≤ l := by
    have h := Real.log_lt_log (Real.exp_pos _) ha.2.2.2.2.2.1
    rw [Real.log_exp] at h
    change 1 ≤ Real.log (F i).scale
    linarith [Real.add_one_le_exp 1]
  have hl' : 0 < l := zero_lt_one.trans_le hl
  have hU : 0 < a.U := zero_lt_one.trans_le ha.1
  have hV : 0 < a.V := zero_lt_one.trans_le ha.2.1
  have hQ : 0 < a.Q1 := zero_lt_one.trans_le ha.2.2.1
  have hVx : a.V ≤ x := by
    change a.V ≤ a.U*a.V
    exact le_mul_of_one_le_left hV.le ha.1
  have hlog : 1+Real.log (2*a.V) ≤ 3*l := by
    have hVlog := Real.log_le_log hV hVx
    rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hV.ne']
    linarith [Real.log_two_lt_d9]
  have hlogpos : 0 ≤ 1+Real.log (2*a.V) :=
    add_nonneg zero_le_one (Real.log_nonneg (by linarith [ha.2.1]))
  have hpow : x^(-σ/2) ≤ 1/l^P := by
    rw [show -σ/2 = -(σ/2) by ring, Real.rpow_neg hx.le, ← one_div]
    exact one_div_le_one_div_of_le (pow_pos hl' _) (hp x hpx)
  let I := dyadicIndexCarrier (actualProductCap a)
  have hblock (j k : ℕ) (hj : j ∈ I) (hk : k ∈ I) :
      ‖actualDyadicDeletedSignedBlock a j k‖ ≤ Real.sqrt D*x/l^(N+2) := by
    let Y := a.Q1*(2:ℝ)^j
    let T := a.U/l^sep
    let H := actualSquareE2Cutoff a j k
    have hY : 0 < Y := by dsimp only [Y]; positivity
    have hE := (hE2 ha hc₀ j k sep hex Kblock hKblock (hSpec i hbx j k hj hk)).1
    change ‖actualSquareRetainedCRT a j k T H‖/a.V ≤ _ at hE
    rw [actualSquareRetainedCRT_eq_V_mul_actualSquareE2 a j k T ha, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hV, mul_div_cancel_left₀ _ hV.ne'] at hE
    have hBudget : ‖actualSquareE2 a j k T‖ ≤ R*a.U^2/(Y*l^P) := by
      calc
        _ ≤ R*(a.U^2/Y)*x^(-σ/2) := hE.trans_eq (by dsimp only [R,Y,x]; ring)
        _ ≤ R*(a.U^2/Y)*(1/l^P) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = _ := by ring
    have hBracket :
        a.V*(actualSquareE2 a j k T).re + C*a.V*a.U^2/(Y*l^P) ≤
          (R+C)*a.V*a.U^2/(Y*l^P) := by
      calc
        _ ≤ a.V*(R*a.U^2/(Y*l^P)) + C*a.V*a.U^2/(Y*l^P) :=
          add_le_add (mul_le_mul_of_nonneg_left
            ((Complex.re_le_norm _).trans hBudget) hV.le) le_rfl
        _ = _ := by ring
    have hBracket0 : 0 ≤ (R+C)*a.V*a.U^2/(Y*l^P) := by positivity
    have hmult : 4*a.V*Y*(1+Real.log (2*a.V))^E ≤ 4*a.V*Y*(3*l)^E :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlogpos hlog _) (by positivity)
    have hsquare : ‖actualDyadicDeletedSignedBlock a j k‖^2 ≤
        (Real.sqrt D*x/l^(N+2))^2 := by
      calc
        _ ≤ (4*a.V*Y*(1+Real.log (2*a.V))^E) *
            (a.V*(actualSquareE2 a j k T).re + C*a.V*a.U^2/(Y*l^P)) := by
          have h := hCauchy i hcx j k
          change ‖actualDyadicSignedBlock a j k - actualDyadicExactProductCorrection a j k‖^2 ≤ _ at h
          rw [actualDyadicSignedBlock_eq_deleted_add_correction a ha, add_sub_cancel_right] at h
          exact h
        _ ≤ (4*a.V*Y*(1+Real.log (2*a.V))^E) * ((R+C)*a.V*a.U^2/(Y*l^P)) :=
          mul_le_mul_of_nonneg_left hBracket (by positivity)
        _ ≤ (4*a.V*Y*(3*l)^E) * ((R+C)*a.V*a.U^2/(Y*l^P)) :=
          mul_le_mul_of_nonneg_right hmult hBracket0
        _ = _ := by
          rw [div_pow, mul_pow (Real.sqrt D) x 2, Real.sq_sqrt hD,
            mul_pow (3:ℝ) l E, show P = (N+2)*2+E by dsimp only [P]; omega,
            pow_add, pow_mul l (N+2) 2]
          dsimp only [D]
          unfold x MediumAtom.scale
          field_simp [hY.ne', hl'.ne']
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsquare
  let Z := x^(1/(Real.log (Real.log x))^3)
  let y := x^(1/Real.log (Real.log x))
  let S := ∑ j ∈ I, ∑ k ∈ I, actualDyadicDeletedSignedBlock a j k
  let Tail := smoothTailSignedError a Z y
  have hIdx : (I.card:ℝ) ≤ L*l := f041DyadicIndexCount ha hσ hl
  have hSum : ‖S‖ ≤ L^2*Real.sqrt D*x/l^N := calc
    _ ≤ ∑ j ∈ I, ∑ k ∈ I, ‖actualDyadicDeletedSignedBlock a j k‖ :=
      (norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ _ ∈ I, ∑ _ ∈ I, Real.sqrt D*x/l^(N+2) :=
      sum_le_sum fun j hj => sum_le_sum fun k hk => hblock j k hj hk
    _ = (I.card:ℝ)^2*(Real.sqrt D*x/l^(N+2)) := by
      rw [sum_const, nsmul_eq_mul, sum_const, nsmul_eq_mul]
      ring
    _ ≤ (L*l)^2*(Real.sqrt D*x/l^(N+2)) := by gcongr
    _ = _ := by
      rw [pow_add]
      field_simp [hl'.ne']
  have hRes : ‖a.signedError-Tail-S‖ ≤ x/l^N := by
    simpa only [Real.rpow_natCast] using hRestore c₀ a hc₀ ha hrx
  have hTail' : ‖Tail‖ ≤ CT*x/l^N := ht x htx κ c₀ a rfl ha
  have hN : A ≤ (N:ℝ) := Nat.le_ceil _
  calc
    ‖a.signedError‖ = ‖a.signedError-Tail-S+Tail+S‖ := by congr 1; ring
    _ ≤ (‖a.signedError-Tail-S‖+‖Tail‖)+‖S‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ x/l^N+CT*x/l^N+L^2*Real.sqrt D*x/l^N :=
      add_le_add (add_le_add hRes hTail') hSum
    _ = Cout*x/l^N := by dsimp only [Cout]; ring
    _ ≤ Cout*x/l^A := by
      apply div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hl' _)
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hl hN

end
end ImbalancedChen.Part3.M001
