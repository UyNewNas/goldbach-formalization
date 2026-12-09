import ImbalancedChen.P3BActualFarLowBetaMiddleBudget

namespace ImbalancedChen.P3BActualTaggedSmoothRemainder
noncomputable section
open Classical Finset Filter Part3 Part3.M001
open scoped BigOperators Topology
open P3BActualMediumFamily
open private conductor_log_power_le conductor_log_payment from ImbalancedChen.P3BActualTaggedConductorBudget
open private low_sw_rescale from ImbalancedChen.P3BActualTaggedLowConductorUniform

private theorem middle_energy_rescale (C U t k l x : ℝ) (a : ℕ)
    (hC : 0 ≤ C) (hl : 0 < l) (hx : 0 < x) (hmove : l ≤ k*x) :
    C*t^2*U^2/x^(2*a) ≤ (Real.sqrt C*k^a*U/l^a*t)^2 := by
  calc
    _ = C*U^2*t^2/x^(2*a) := by ring
    _ ≤ (C*k^(2*a)*U^2/l^(2*a))*t^2 :=
      low_sw_rescale C (U^2) (t^2) k l x (2*a) (by positivity) hl hx hmove
    _ = _ := by
      rw [mul_comm 2 a, pow_mul, pow_mul]
      simp only [mul_pow,div_pow,Real.sq_sqrt hC]

private theorem middle_main_cancel (c U V l : ℝ) (j p : ℕ) (hl : l ≠ 0) :
    3*l^j*(c*U/l^(j+10+p))*V*(2*l)^2*(2*l)^8 =
      3072*c*(U*V)/l^p := by
  rw [pow_add,pow_add,mul_pow (2:ℝ) l 2,mul_pow (2:ℝ) l 8]
  have h : l^10 = l^2*l^8 := by rw [←pow_add]
  rw [h]
  generalize hj : l^j = lj
  generalize hp : l^p = lp
  have hj0 : lj ≠ 0 := hj ▸ pow_ne_zero _ hl
  have hp0 : lp ≠ 0 := hp ▸ pow_ne_zero _ hl
  field_simp [hl,hj0,hp0]
  ring

/-- Uniform logarithmic owner budget for the actual middle divisor slice.
The original beta threshold is used, and the precision is fixed before
choosing the existing BDH accuracy and the eventual threshold. -/
theorem eventually_owner_middle_pool_logAccuracy
    (P p K : ℕ) (hK : 2 ≤ K) {b trim width ζ κ : ℝ}
    (hwidth : 0 < width) (hζ : 0 < ζ) (hζmax : ζ ≤ 1/1000)
    (hκ : 0 < κ) (hgap : 1/(1+κ) < 1-trim-width) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (s : Row K b trim width ζ), s.N = N →
      ∀ owner ∈ s.ownerBank, ∀ R S : ℕ,
        (∑ q ∈ Icc 1 N, ‖lowBetaFarMiddleDivisor R S (middleDivisorCutoff N ζ κ)
          N q (nearWidth N) (s.ownerAtom owner) (farBetaThreshold P N)‖) ≤
          C*(N:ℝ)/Real.log (N:ℝ)^p := by
  let j := farBetaMomentExponent+6+P
  let a := j+10+p
  obtain ⟨C,hC,hBDH⟩ := eventually_owner_middleBDH K hK (b:=b) hwidth hζ hζmax hκ hgap (↑(2*a):ℝ)
  obtain ⟨N₀,_,hSrc⟩ := exists_actual_medium_family_nonmodulus_licences K hK (b:=b) hwidth hκ hζ hgap
  obtain ⟨CN,hCN,hNear⟩ := lowBeta_near_abs_mass_power
  let c := Real.sqrt C*(1+κ)^a
  let L := 2048*Real.exp width
  have hc : 0 < c := mul_pos (Real.sqrt_pos.2 hC) (pow_pos (by positivity) _)
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨3072*c*L+64*CN,by positivity,?_⟩
  filter_upwards [hBDH,eventually_ge_atTop N₀,eventually_ge_atTop (2:ℕ),
    eventually_one_le_nat_log,
    conductor_log_power_le (p+5) (show 0 < (89/1000:ℝ) by norm_num)] with N hBDHN hN₀ hN hl1 hpay
  intro s hs owner ho R S
  let d := s.ownerAtom owner
  let H := middleDivisorCutoff N ζ κ
  let l := Real.log (N:ℝ)
  have hl : 0 < l := zero_lt_one.trans_le hl1
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hNpos : (0:ℝ) < N := zero_lt_one.trans_le hN1
  obtain ⟨hH,hHV,hV,henergy⟩ := hBDHN s hs owner ho
  change 1 ≤ H at hH
  change (H:ℝ) ≤ d.V at hHV
  change 1 ≤ d.V at hV
  obtain ⟨u,huN,hu⟩ := s.ownerAtom_in_family ho
  have huN' := huN.trans hs
  let i : {s : Row K b trim width ζ // N₀ ≤ s.N} := ⟨u,huN'.symm ▸ hN₀⟩
  obtain ⟨hU,_,hx,hTop,hMove,_,_,hAlpha,_,hBeta⟩ := hSrc i
  change 1 ≤ u.atom.U at hU
  change Real.exp (Real.exp 1) < u.atom.scale at hx
  change (1/L)*u.atom.scale ≤ (u.atom.residue.natAbs:ℝ) at hTop
  change (u.atom.residue.natAbs:ℝ) ≤ u.atom.scale^(1+κ) at hMove
  change ∀ n ∈ u.atom.alphaCarrier, ‖u.atom.alpha n‖ ≤ 1 at hAlpha
  change ∀ m ∈ u.atom.betaCarrier, ‖u.atom.beta m‖ ≤ (m.divisors.card:ℝ)^11 at hBeta
  rw [u.atom_residue,Int.natAbs_natCast,huN',hu] at hTop hMove
  rw [hu] at hU hx hAlpha hBeta
  have hx1 : 1 < d.scale := (Real.one_lt_exp_iff.mpr (Real.exp_pos 1)).trans hx
  have hxpos : 0 < d.scale := zero_lt_one.trans hx1
  have hlogx : 0 < Real.log d.scale := Real.log_pos hx1
  have hLogMove : l ≤ (1+κ)*Real.log d.scale := by
    have hh := Real.log_le_log hNpos hMove
    rw [Real.log_rpow hxpos] at hh
    exact hh
  have hUpper : d.scale ≤ L*(N:ℝ) := by
    have hq : d.scale/L ≤ N := by simpa only [one_div,div_eq_mul_inv,one_mul,mul_comm] using hTop
    simpa only [mul_comm] using (div_le_iff₀ hL).mp hq
  have hHpow : (H:ℝ) ≤ (N:ℝ)^(1/1000:ℝ) := by
    have h0 : (H:ℝ) ≤ (N:ℝ)^(ζ/(1+κ)) := Nat.floor_le (by positivity)
    refine h0.trans (Real.rpow_le_rpow_of_exponent_le hN1 ?_)
    apply (div_le_iff₀ (by positivity : 0 < 1+κ)).mpr
    nlinarith only [hζmax,hκ]
  have hHN : (H:ℝ) ≤ N := hHpow.trans (Real.rpow_le_self_of_one_le hN1 (by norm_num))
  have hLH : 1+Real.log (H:ℝ) ≤ 2*l := by
    have hlog := Real.log_le_log (by exact_mod_cast hH) hHN
    linarith only [hlog,hl1]
  have hLQ : 1+l ≤ 2*l := by linarith only [hl1]
  let E := c*d.U/l^a
  have hE : 0 ≤ E := by dsimp [E]; exact div_nonneg (mul_nonneg hc.le (zero_le_one.trans hU)) (pow_nonneg hl.le _)
  have hEbdh (k : ℕ) (hk : 0 < k) :
      (∑ e ∈ Icc 1 H, centeredEnergy d.alphaCarrier d.alpha e k) ≤
        (E*(k.divisors.card:ℝ))^2 := by
    have hh := henergy k hk
    change (∑ e ∈ Icc 1 H, centeredEnergy d.alphaCarrier d.alpha e k) ≤
      C*(k.divisors.card:ℝ)^2*d.U^2/(Real.log d.scale)^(↑(2*a):ℝ) at hh
    rw [Real.rpow_natCast] at hh
    exact hh.trans (middle_energy_rescale C d.U (k.divisors.card:ℝ) (1+κ) l (Real.log d.scale) a hC.le hl hlogx hLogMove)
  have hT : 0 < farBetaThreshold P N := pow_pos hl _
  have hpool := lowBetaFarMiddleDivisor_pool_le R S H N N (nearWidth N) d (farBetaThreshold P N) E
    (by omega) hH hV hHV hT hE hEbdh
  have hnear := hNear N hN d (farBetaThreshold P N) hAlpha hBeta
  have hMain : 3*farBetaThreshold P N*E*d.V*(2*l)^2*(2*l)^8 ≤
      (3072*c*L)*(N:ℝ)/l^p := by
    calc
      _ = 3072*c*d.scale/l^p := middle_main_cancel c d.U d.V l j p hl.ne'
      _ ≤ _ := by
        rw [mul_assoc (3072*c) L (N:ℝ)]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hUpper (by positivity)) (by positivity)
  have hNearPay : 2*(CN*(N:ℝ)^(91/100:ℝ))*((N:ℝ)^(1/1000:ℝ)*(2*l))*(2*l)^4 ≤
      64*CN*(N:ℝ)/l^p := by
    calc
      _ = (64*CN)*(l^5*(N:ℝ)^(1-89/1000:ℝ)) := by
        rw [show (1-89/1000:ℝ)=91/100+1/1000 by norm_num, Real.rpow_add hNpos, mul_pow (2:ℝ) l 4]
        ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left
        (conductor_log_payment p 5 (N:ℝ) (89/1000) hNpos hl hpay) (by positivity : 0 ≤ 64*CN)).trans_eq (by ring)
  calc
    _ ≤ _ := hpool
    _ ≤ 3*farBetaThreshold P N*E*d.V*(2*l)^2*(2*l)^8 +
        2*(CN*(N:ℝ)^(91/100:ℝ))*((N:ℝ)^(1/1000:ℝ)*(2*l))*(2*l)^4 := by
      apply add_le_add
      · exact mul_le_mul
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hLH 2)
            (by positivity))
          (pow_le_pow_left₀ (by positivity) hLQ 8) (by positivity) (by positivity)
      · exact mul_le_mul
          (mul_le_mul (mul_le_mul_of_nonneg_left hnear (by norm_num))
            (mul_le_mul hHpow hLH (by positivity) (by positivity))
            (by positivity) (by positivity))
          (pow_le_pow_left₀ (by positivity) hLQ 4) (by positivity) (by positivity)
    _ ≤ _ := (add_le_add hMain hNearPay).trans_eq (by rw [add_mul,add_div])

end
end ImbalancedChen.P3BActualTaggedSmoothRemainder
