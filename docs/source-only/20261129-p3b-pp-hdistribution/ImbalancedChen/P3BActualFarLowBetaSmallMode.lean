import ImbalancedChen.P3BActualFarLowBetaNearMass

namespace ImbalancedChen.P3BActualTaggedSmoothRemainder
noncomputable section
open Classical Finset Filter Part3 Part3.M001
open scoped BigOperators Topology
open P3BActualMediumFamily P3BActualTaggedHighRank P3BActualTaggedGroupTensor
open P3BActualTaggedRegularMedium P3BActualTaggedRegularSum P3BActualTaggedUnitSlots
open P4AUpperTaggedParityCompiler («universe» label)
open P5Z.ActualCompactWeightedSlots P5Z.ActualComputedWLocalScale
open private betaMass_le ownerError_le_active_pool from ImbalancedChen.P3BActualTaggedLowConductor
open private low_sw_rescale low_mode_budget_cancel from ImbalancedChen.P3BActualTaggedLowConductorUniform
open private conductor_log_power_le conductor_log_payment from ImbalancedChen.P3BActualTaggedConductorBudget

def modeHighFarSmallDivisorAbove {K : ℕ} {b trim width ζ : ℝ} (R D P B : ℕ)
    (s : Row K b trim width ζ) (cap : ℕ) (w z tau L : ℝ)
    (keep : List ℕ → Bool) (tag : ℕ → List Bool) : ℂ :=
  s.modeScalar * ∑ owner ∈ s.ownerBank,
    let d := s.ownerAtom owner
    ∑ key ∈ highCells keep tag s.N cap w z tau \
        physicalEligibleCells s.N cap w z tau L ζ d keep tag,
      ∑ a ∈ actualSmallRosserSupport s.N cap w,
        ∑ q ∈ «universe» s.N cap w z with label tag s.N tau q = key,
          signedSmall s.N cap w L (word key).length a *
            (if (s.N : ℝ)^(21/100:ℝ) < (↑(a*q):ℝ) ∧
              ∀ j, ¬unitSlotLegal s.N ζ d j (a*q)
              then (if D < a*q then lowBetaFarSmallDivisor R ⌊Real.log (s.N:ℝ)^B⌋₊ s.N (a*q)
                (nearWidth s.N) d (farBetaThreshold P s.N) else 0) else 0)

private theorem small_sw_cancel (C U V H l : ℝ) (B M P : ℕ)
    (hl : l ≠ 0) :
    l^B*(C*U/l^(B+M+16+(P+2)))*((2*V)*(H*l)^M)*(2*l)^16 =
      ((2:ℝ)^17*C*H^M)*(U*V)/l^(P+2) := by
  rw [mul_pow H l M, mul_pow (2:ℝ) l 16]
  have hex : l^(B+M+16+(P+2)) = l^B*l^M*l^16*l^(P+2) := by
    simp only [pow_add]
  rw [hex]
  generalize hH : H^M = hh
  generalize hb : l^B = lb
  generalize hm : l^M = lm
  generalize h16 : l^16 = l16
  generalize hp : l^(P+2) = lp
  have hb0 : lb ≠ 0 := hb ▸ pow_ne_zero _ hl
  have hm0 : lm ≠ 0 := hm ▸ pow_ne_zero _ hl
  have h160 : l16 ≠ 0 := h16 ▸ pow_ne_zero _ hl
  have hp0 : lp ≠ 0 := hp ▸ pow_ne_zero _ hl
  field_simp [hb0,hm0,h160,hp0]

private theorem small_near_cancel (C n l : ℝ) (B : ℕ) :
    (2*l^B)*(C*n)*(2*l)^8 = 512*C*(l^(B+8)*n) := by
  rw [mul_pow (2:ℝ) l 8,pow_add]
  ring

set_option maxHeartbeats 400000 in
/-- Pay the original small centered divisor part using the actual uniform auxiliary SW licence. -/
theorem eventually_modeHighFarSmallDivisor_logAccuracy
    (P B K : ℕ) (hK : 2 ≤ K) {b trim width ζ κ : ℝ}
    (hwidth : 0 < width) (hζ : 0 < ζ) (hκ : 0 < κ)
    (hgap : 1/(1+κ) < 1-trim-width) :
    ∃ Cmode : ℝ, 0 < Cmode ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (s : Row K b trim width ζ), s.N = N →
      ∀ (R D cap : ℕ) (w z tau L : ℝ) (keep : List ℕ → Bool) (tag : ℕ → List Bool),
        let Q := P4AUpperTaggedBetaAttachment.support N cap w z
        let ρ := P4AUpperTaggedBetaAttachment.rho keep tag N cap w z tau L
        (∀ q ∈ Q, ρ q ≠ 0 → (q:ℝ) ≤ (N:ℝ)^(3/5:ℝ)) →
        ‖modeHighFarSmallDivisorAbove R D P B s cap w z tau L keep tag‖ ≤
          Cmode*(N:ℝ)/Real.log (N:ℝ)^P := by
  let A : ℕ := B + 2047 + 16 + (P+2)
  have hA : (0:ℝ) < A := by
    exact_mod_cast (show 0 < A by dsimp only [A]; omega)
  obtain ⟨N₀,hSW,hSrc⟩ := exists_actual_medium_family_nonmodulus_licences K hK
    (b := b) hwidth hκ hζ hgap
  obtain ⟨C,hC,x₀,hx₀,hUniform⟩ := hSW (A:ℝ) hA
  obtain ⟨CN,hCN,hNear⟩ := lowBeta_near_abs_mass_power
  let T : ℝ := 2048*Real.exp width
  let H : ℝ := 2+|Real.log (2*T)|
  let C₁ := (2:ℝ)^17*C*(1+κ)^A*H^2047*T + 512*CN
  have hT : 0 < T := by dsimp [T]; positivity
  have hH : 0 < H := by dsimp [H]; positivity
  have hκ1 : 0 < 1+κ := add_pos zero_lt_one hκ
  have hC₁ : 0 < C₁ := by dsimp [C₁]; positivity
  refine ⟨36*13*C₁, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop N₀, eventually_ge_atTop (2:ℕ),
    eventually_one_le_nat_log,
    conductor_log_power_le ((P+2)+(B+8)) (show 0 < (9/100:ℝ) by norm_num),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (x₀^(1+κ)))] with N hN₀ hN hl1 hpow hLarge
  intro s hs R D cap w z tau L keep tag Q ρ hCap
  let l := Real.log (N:ℝ)
  let J := ⌊l^B⌋₊
  let S := Q.filter (fun q => ρ q ≠ 0)
  have hl : 0 < l := zero_lt_one.trans_le hl1
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hNpos : (0:ℝ) < N := zero_lt_one.trans_le hN1
  have hS : S ⊆ Icc 1 N := by
    intro q hq
    obtain ⟨hqQ,hqn⟩ := mem_filter.mp hq
    refine mem_Icc.mpr ⟨Nat.pos_of_ne_zero
      (P4AUpperTaggedBetaAttachment.support_squarefree _ _ _ _ hqQ).ne_zero,?_⟩
    have h := (hCap q hqQ hqn).trans (Real.rpow_le_self_of_one_le hN1 (by norm_num))
    exact_mod_cast h
  have howner (owner : P5Z.HBRightClosedDyadicRoles.Block) (ho : owner ∈ s.ownerBank) :
      (∑ q ∈ S, ‖if D < q then lowBetaFarSmallDivisor R J N q (nearWidth N) (s.ownerAtom owner) (farBetaThreshold P N) else 0‖) ≤
        C₁*(N:ℝ)/l^(P+2) := by
    let d := s.ownerAtom owner
    obtain ⟨u,huN,hu⟩ := s.ownerAtom_in_family ho
    have huN' := huN.trans hs
    let i : {s : Row K b trim width ζ // N₀ ≤ s.N} := ⟨u,huN'.symm ▸ hN₀⟩
    obtain ⟨hU,hV,_,hTop,hMove,_,_,hAlpha,_,hBeta⟩ := hSrc i
    change 1 ≤ u.atom.U at hU
    change 1 ≤ u.atom.V at hV
    change (1/T)*u.atom.scale ≤ (u.atom.residue.natAbs:ℝ) at hTop
    change (u.atom.residue.natAbs:ℝ) ≤ u.atom.scale^(1+κ) at hMove
    change ∀ n ∈ u.atom.alphaCarrier, ‖u.atom.alpha n‖ ≤ 1 at hAlpha
    change ∀ m ∈ u.atom.betaCarrier, ‖u.atom.beta m‖ ≤ (m.divisors.card:ℝ)^11 at hBeta
    rw [u.atom_residue,Int.natAbs_natCast,huN',hu] at hTop hMove
    rw [hu] at hU hV hAlpha hBeta
    have hUd : 1 ≤ d.U := hU
    have hVd : 1 ≤ d.V := hV
    have hUn : 0 ≤ d.U := zero_le_one.trans hUd
    have hVn : 0 ≤ d.V := zero_le_one.trans hVd
    have hxnonneg : 0 ≤ d.scale := mul_nonneg hUn hVn
    have hx0 : x₀ ≤ d.scale := by
      by_contra hn
      have hlt := Real.rpow_lt_rpow hxnonneg (lt_of_not_ge hn) hκ1
      exact (not_lt_of_ge hLarge) (hMove.trans_lt hlt)
    have hx : 1 < d.scale := hx₀.trans_le hx0
    have hxpos : 0 < d.scale := zero_lt_one.trans hx
    have hlogx : 0 < Real.log d.scale := Real.log_pos hx
    have hLogMove : l ≤ (1+κ)*Real.log d.scale := by
      have hh := Real.log_le_log hNpos hMove
      rw [Real.log_rpow hxpos] at hh
      simpa [l,mul_comm] using hh
    have hUpper : d.scale ≤ T*(N:ℝ) := by
      have hq : d.scale/T ≤ N := by simpa only [one_div,div_eq_mul_inv,one_mul,mul_comm] using hTop
      simpa only [mul_comm] using (div_le_iff₀ hT).mp hq
    have hVx : d.V ≤ d.scale := by
      change d.V ≤ d.U*d.V
      exact le_mul_of_one_le_left (zero_le_one.trans hV) hU
    have h2Vpos : 0 < 2*d.V := mul_pos (by norm_num) (zero_lt_one.trans_le hVd)
    have h2Tpos : 0 < 2*T := mul_pos (by norm_num) hT
    have hLogB : 1+Real.log (2*d.V) ≤ H*l := by
      have h2VUpper : 2*d.V ≤ (2*T)*(N:ℝ) := by
        calc
          2*d.V ≤ 2*(T*(N:ℝ)) :=
            mul_le_mul_of_nonneg_left (hVx.trans hUpper) (by norm_num)
          _ = _ := (mul_assoc _ _ _).symm
      have hh := Real.log_le_log h2Vpos h2VUpper
      rw [Real.log_mul h2Tpos.ne' hNpos.ne'] at hh
      dsimp only [H,l] at hh ⊢
      have hAbs := le_abs_self (Real.log (2*T))
      nlinarith only [hh,hAbs,hl1,mul_nonneg (abs_nonneg (Real.log (2*T))) (sub_nonneg.mpr hl1)]
    let E := C*(1+κ)^A*d.U/l^A
    have hE : 0 ≤ E := div_nonneg (mul_nonneg (mul_nonneg hC.le (pow_nonneg hκ1.le A)) hUn) (pow_nonneg hl.le A)
    have hSWd (k f a : ℕ) (hk : 0<k) (hf : 0<f) (_hfR : f≤J) (ha : a.Coprime f) :
        ‖d.auxSWError k f a‖ ≤ E*(k.divisors.card:ℝ) := by
      have h := hUniform i (by change x₀ ≤ u.atom.scale; rw [hu]; exact hx0)
        k f a hk hf ha
      change ‖u.atom.auxSWError k f a‖ ≤ C*u.atom.U*((k.divisors.card:ℝ)^1)/
        (Real.log u.atom.scale)^(A:ℝ) at h
      rw [hu,pow_one,Real.rpow_natCast] at h
      exact h.trans (low_sw_rescale C d.U (k.divisors.card:ℝ) (1+κ) l
        (Real.log d.scale) A
        (mul_nonneg (mul_nonneg hC.le hUn) (Nat.cast_nonneg _)) hl hlogx hLogMove)
    let TB := farBetaThreshold P N
    have hpool := lowBetaFarSmallDivisor_pool_le R J N N (nearWidth N) d TB E (by omega) hE
      (fun q hq e he _heq heJ a ha => hSWd q e a (mem_Icc.mp hq).1 he heJ ha)
    have hmass := betaMass_le d hV hBeta
    have hJ : (J:ℝ) ≤ l^B := Nat.floor_le (pow_nonneg hl.le B)
    have hbeta : (∑ m ∈ d.betaCarrier, ‖lowBeta d TB m‖) ≤ (2*d.V)*(H*l)^2047 := by
      calc
        _ ≤ ∑ m ∈ d.betaCarrier, ‖d.beta m‖ := by
          apply sum_le_sum
          intro m _
          unfold lowBeta
          split_ifs <;> simp
        _ ≤ _ := hmass.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (add_nonneg zero_le_one
            (Real.log_nonneg (by linarith only [hVd] : 1 ≤ 2*d.V))) hLogB _)
          (by positivity))
    have hnear := hNear N hN d TB hAlpha hBeta
    have hL : 1+l ≤ 2*l := by linarith only [hl1]
    have hJ1 : (J:ℝ)+1 ≤ 2*l^B := by
      have hp : 1 ≤ l^B := one_le_pow₀ hl1
      exact (add_le_add hJ hp).trans_eq (by ring)
    have hpay : l^(B+8)*(N:ℝ)^(1-9/100:ℝ) ≤ (N:ℝ)/l^(P+2) := conductor_log_payment (P+2) (B+8) (N:ℝ) (9/100) hNpos hl hpow
    have hSWpay : (l^B)*E*((2*d.V)*(H*l)^2047)*(2*l)^16 ≤
        ((2:ℝ)^17*C*(1+κ)^A*H^2047*T)*(N:ℝ)/l^(P+2) := by
      calc
        _ = ((2:ℝ)^17*C*(1+κ)^A*H^2047)*d.scale/l^(P+2) := by
          exact (small_sw_cancel (C*(1+κ)^A) d.U d.V H l B 2047 P hl.ne').trans
            (by simp only [MediumAtom.scale,mul_assoc])
        _ ≤ _ := by
          rw [mul_assoc ((2:ℝ)^17*C*(1+κ)^A*H^2047) T (N:ℝ)]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hUpper (by positivity)) (by positivity)
    have hNearPay : (2*l^B)*(CN*(N:ℝ)^(91/100:ℝ))*(2*l)^8 ≤
        512*CN*(N:ℝ)/l^(P+2) := by
      calc
        _ = 512*CN*(l^(B+8)*(N:ℝ)^(1-9/100:ℝ)) := by
          rw [show (1-9/100:ℝ)=91/100 by norm_num]
          exact small_near_cancel CN ((N:ℝ)^(91/100:ℝ)) l B
        _ ≤ _ := (mul_le_mul_of_nonneg_left hpay (by positivity : 0 ≤ 512*CN)).trans_eq (by ring)
    calc
      _ ≤ ∑ q ∈ S, ‖lowBetaFarSmallDivisor R J N q (nearWidth N) d TB‖ := by
        apply sum_le_sum
        intro q _
        by_cases hd : D < q
        · rw [if_pos hd]
        · rw [if_neg hd,norm_zero]
          exact norm_nonneg _
      _ ≤ ∑ q ∈ Icc 1 N, ‖lowBetaFarSmallDivisor R J N q (nearWidth N) d TB‖ :=
        sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => norm_nonneg _)
      _ ≤ _ := hpool
      _ ≤ (l^B)*E*((2*d.V)*(H*l)^2047)*(2*l)^16 +
          (2*l^B)*(CN*(N:ℝ)^(91/100:ℝ))*(2*l)^8 := by
        apply add_le_add
        · exact mul_le_mul
            (mul_le_mul (mul_le_mul_of_nonneg_right hJ hE) hbeta
              (sum_nonneg fun _ _ => norm_nonneg _) (by positivity))
            (pow_le_pow_left₀ (by positivity) hL 16) (by positivity) (by positivity)
        · exact mul_le_mul
            (mul_le_mul hJ1 hnear (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity)
              (by positivity)) (pow_le_pow_left₀ (by positivity) hL 8) (by positivity) (by positivity)
      _ ≤ _ := by
        dsimp only [C₁]
        exact (add_le_add hSWpay hNearPay).trans_eq (by rw [add_mul,add_div])
  have hsum : ‖modeHighFarSmallDivisorAbove R D P B s cap w z tau L keep tag‖ ≤
      ‖s.modeScalar‖*(13*(C₁*N/l^(P+2))) := by
    unfold modeHighFarSmallDivisorAbove
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ owner ∈ s.ownerBank, C₁*N/l^(P+2) := by
        apply sum_le_sum
        intro owner ho
        rw [hs]
        exact (ownerError_le_active_pool N cap w z tau L ζ (s.ownerAtom owner)
          keep tag (fun q => if D < q then lowBetaFarSmallDivisor R J N q (nearWidth N)
          (s.ownerAtom owner) (farBetaThreshold P N) else 0)).trans (howner owner ho)
      _ = (s.ownerBank.card:ℝ)*(C₁*N/l^(P+2)) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast s.ownerBank_card) (by positivity)
  have hsc := modeScalar_norm_le_log_sq s (hs.symm ▸ hN) (hs.symm ▸ hl1)
  rw [hs] at hsc
  exact (hsum.trans (mul_le_mul_of_nonneg_right hsc (by positivity))).trans_eq
    (low_mode_budget_cancel C₁ (N:ℝ) l P hl.ne')

end
end ImbalancedChen.P3BActualTaggedSmoothRemainder

