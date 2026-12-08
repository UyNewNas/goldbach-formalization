import ImbalancedChen.P3BActualTaggedConductorBandRemainder

/-! Pay the remaining original conductor band up to the square-root/log
endpoint of the same large-sieve estimate. The physical Above cutoff,
actual tagged coefficient and original owner bank are unchanged. -/
namespace ImbalancedChen.P3BActualTaggedSmoothRemainder

noncomputable section
open Classical Finset Filter Part3 Part3.M001
open scoped BigOperators Topology
open P3BActualMediumFamily P3BActualTaggedHighRank P3BActualTaggedGroupTensor
open P3BActualTaggedRegularMedium P3BActualTaggedRegularSum P3BActualTaggedUnitSlots
open P5Z.ActualCompactWeightedSlots P5Z.ActualComputedWLocalScale
open P3BSubhalfHighGlobal
open private log2_height_le log2_mono_of_le from ImbalancedChen.P3BSubhalfHighGlobal
open private subhalf_floor_log_lower subhalf_shell_factor subhalf_shell_budget_cancel
  from ImbalancedChen.P3BActualTaggedHighConductorSubhalf
open private conductor_log_power_le conductor_cross_le_power conductor_log_payment
  from ImbalancedChen.P3BActualTaggedConductorBudget
open private modeHighRemainderAbove_sub_conductor_le_pool
  from ImbalancedChen.P3BActualTaggedConductorBandRemainder
open private low_mode_budget_cancel from ImbalancedChen.P3BActualTaggedLowConductorUniform

private theorem eventually_logHalf_budget (P k : ℕ) {T a : ℝ}
    (hT : 1 ≤ T) (ha : 0 < a) :
    ∀ᶠ N : ℕ in atTop, ∀ U V f : ℝ,
      0 ≤ U → 0 ≤ V → 0 < f →
      (N:ℝ)^a ≤ U → (N:ℝ)^a ≤ V → U*V ≤ T*(N:ℝ) →
      f ≤ Real.sqrt (N:ℝ)/Real.log (N:ℝ)^(P+k) →
      Real.log (N:ℝ)^(P+k) ≤ 2*f →
      Real.log (N:ℝ)^k *
          (U*V/f + U*Real.sqrt V + V*Real.sqrt U + f*Real.sqrt (U*V)) ≤
        5*T*(N:ℝ)/Real.log (N:ℝ)^P := by
  have hlog : ∀ᶠ N : ℕ in atTop, 1 ≤ Real.log (N:ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop _)
  filter_upwards [hlog,eventually_ge_atTop (2:ℕ),
    conductor_log_power_le (P+k) (half_pos ha)] with N hl hn hpa
  intro U V f hU hV hf hUlow hVlow hUV hfHalf hflog
  let l := Real.log (N:ℝ)
  have hn0 : (0:ℝ) < N := by positivity
  have hl0 : 0 < l := zero_lt_one.trans_le hl
  have hT0 : 0 ≤ T := zero_le_one.trans hT
  have hsqrtT : Real.sqrt T ≤ T := by
    apply Real.sqrt_le_iff.mpr ⟨hT0,?_⟩
    simpa only [mul_one,pow_two] using mul_le_mul_of_nonneg_left hT hT0
  have hfirst : U*V/f ≤ 2*T*(N:ℝ)/l^(P+k) := by
    calc
      _ ≤ T*(N:ℝ)/f := div_le_div_of_nonneg_right hUV hf.le
      _ = (2*T*(N:ℝ))/(2*f) := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (pow_pos hl0 _) hflog
  have hfirstPaid : l^k*(U*V/f) ≤ 2*T*(N:ℝ)/l^P := by
    calc
      _ ≤ l^k*(2*T*(N:ℝ)/l^(P+k)) :=
        mul_le_mul_of_nonneg_left hfirst (pow_nonneg hl0.le _)
      _ = _ := by rw [pow_add]; field_simp [hl0.ne']
  have hcross₁ := conductor_cross_le_power (N:ℝ) U V T a hn0 hU hV hVlow hUV
  have hcross₂ := conductor_cross_le_power (N:ℝ) V U T a hn0 hV hU hUlow
    (by simpa only [mul_comm V U] using hUV)
  have hPaid (Y : ℝ) (hY : Y ≤ T*(N:ℝ)^(1-a/2)) :
      l^k*Y ≤ T*(N:ℝ)/l^P := by
    have hh := conductor_log_payment P k (N:ℝ) (a/2) hn0 hl0 hpa
    calc
      _ ≤ l^k*(T*(N:ℝ)^(1-a/2)) := mul_le_mul_of_nonneg_left hY (by positivity)
      _ = T*(l^k*(N:ℝ)^(1-a/2)) := by ring
      _ ≤ T*((N:ℝ)/l^P) := mul_le_mul_of_nonneg_left hh hT0
      _ = _ := by ring
  have hlast : f*Real.sqrt (U*V) ≤ T*(N:ℝ)/l^(P+k) := by
    calc
      _ ≤ (Real.sqrt (N:ℝ)/l^(P+k))*Real.sqrt (T*(N:ℝ)) :=
        mul_le_mul hfHalf (Real.sqrt_le_sqrt hUV) (Real.sqrt_nonneg _) (by positivity)
      _ = Real.sqrt T*(N:ℝ)/l^(P+k) := by
        rw [Real.sqrt_mul hT0]
        have hh := Real.mul_self_sqrt hn0.le
        calc
          _ = Real.sqrt T*(Real.sqrt (N:ℝ)*Real.sqrt (N:ℝ))/l^(P+k) := by ring
          _ = _ := by rw [hh]
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hsqrtT hn0.le) (by positivity)
  have hlastPaid : l^k*(f*Real.sqrt (U*V)) ≤ T*(N:ℝ)/l^P := by
    calc
      _ ≤ l^k*(T*(N:ℝ)/l^(P+k)) := mul_le_mul_of_nonneg_left hlast (by positivity)
      _ = _ := by rw [pow_add]; field_simp [hl0.ne']
  calc
    _ = l^k*(U*V/f) + l^k*(U*Real.sqrt V) +
        l^k*(V*Real.sqrt U) + l^k*(f*Real.sqrt (U*V)) := by ring
    _ ≤ 2*T*(N:ℝ)/l^P + T*(N:ℝ)/l^P + T*(N:ℝ)/l^P + T*(N:ℝ)/l^P :=
      add_le_add (add_le_add (add_le_add hfirstPaid (hPaid _ hcross₁))
        (hPaid _ hcross₂)) hlastPaid
    _ = _ := by ring

set_option maxHeartbeats 600000 in
private theorem eventually_owner_logHalfBand
    (P K : ℕ) (hK : 2 ≤ K) {b trim width ζ κ : ℝ}
    (hwidth : 0 < width) (hζ : 0 < ζ) (hζmax : ζ ≤ 1/1000) (hκ : 0 < κ)
    (hgap : 1/(1+κ) < 1-trim-width) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (s : Row K b trim width ζ), s.N = N →
      ∀ owner ∈ s.ownerBank,
        (∑ q ∈ Icc 1 ⌊(N:ℝ)^(3/5:ℝ)⌋₊,
          ‖highDiscrepancy ⌊(N:ℝ)^(191/384:ℝ)⌋₊ N (s.ownerAtom owner) q -
            highDiscrepancy
              ⌊Real.sqrt (N:ℝ)/Real.log (N:ℝ)^(P+2097158)⌋₊
              N (s.ownerAtom owner) q‖) ≤ C*(N:ℝ)/Real.log (N:ℝ)^P := by
  let M : ℕ := 2097152
  let T : ℝ := 2048*Real.exp width
  let H : ℝ := 2+|Real.log (2*T)|
  let a : ℝ := 2*ζ/(1+κ)
  have hT : 1 ≤ T := by
    have he : 1 ≤ Real.exp width := Real.one_le_exp_iff.mpr hwidth.le
    dsimp only [T]
    linarith
  have hTpos : 0 < T := zero_lt_one.trans_le hT
  have hH : 0 < H := by dsimp [H]; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨N₀,_,hSrc⟩ := exists_actual_medium_family_nonmodulus_licences K hK
    (b := b) hwidth hκ hζ hgap
  have hgrow : ∀ᶠ N : ℕ in atTop, 3*T ≤ (N:ℝ)^a :=
    ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop _)
  have hlog : ∀ᶠ N : ℕ in atTop, 2 ≤ Real.log (N:ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop _)
  refine ⟨3*(2400*H^M)*(5*(9*T)),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop N₀,eventually_ge_atTop (4:ℕ),hgrow,hlog,
    conductor_log_power_le (P+2097159) (show (0:ℝ)<191/384 by norm_num),
    conductor_log_power_le (P+2097158) (show (0:ℝ)<1/384 by norm_num),
    eventually_logHalf_budget (P+1) (M+5) (show 1 ≤ 9*T by linarith) ha]
    with N hN₀ hN hGrow hl hLower hHalf hpay
  intro s hs owner ho
  let l := Real.log (N:ℝ)
  let Q := ⌊(N:ℝ)^(3/5:ℝ)⌋₊
  let R := ⌊(N:ℝ)^(191/384:ℝ)⌋₊
  let D := ⌊Real.sqrt (N:ℝ)/l^(P+2097158)⌋₊
  let d := s.ownerAtom owner
  let U := ⌈2*d.U⌉₊
  let V := ⌈2*d.V⌉₊
  let Z := H^M*l^M
  have hl1 : 1 ≤ l := by linarith only [hl]
  have hlpos : 0 < l := zero_lt_one.trans_le hl1
  have hNpos : (0:ℝ) < N := by positivity
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hQ : (Q:ℝ) ≤ (N:ℝ)^(3/5:ℝ) := Nat.floor_le (by positivity)
  have hD : (D:ℝ) ≤ Real.sqrt (N:ℝ)/l^(P+2097158) := Nat.floor_le (by positivity)
  have hDsqrt : (D:ℝ) ≤ Real.sqrt (N:ℝ) :=
    hD.trans (div_le_self (by positivity) (one_le_pow₀ hl1))
  have h2sqrt : (2:ℝ) ≤ Real.sqrt (N:ℝ) := by
    have hn4 : (4:ℝ) ≤ N := by exact_mod_cast hN
    nlinarith [Real.mul_self_sqrt hNpos.le,Real.sqrt_nonneg (N:ℝ)]
  have h2D : 2*D ≤ N := by
    have hh := mul_le_mul h2sqrt hDsqrt (by positivity) (Real.sqrt_nonneg (N:ℝ))
    rw [Real.mul_self_sqrt hNpos.le] at hh
    exact_mod_cast hh
  have hDNat : D ≤ N := by omega
  have hQN : Q ≤ N := by
    exact_mod_cast hQ.trans (Real.rpow_le_self_of_one_le hN1 (by norm_num))
  have hRD : R ≤ D := by
    apply Nat.floor_mono
    apply (le_div_iff₀ (pow_pos hlpos _)).mpr
    calc
      (N:ℝ)^(191/384:ℝ)*l^(P+2097158) ≤
          (N:ℝ)^(191/384:ℝ)*(N:ℝ)^(1/384:ℝ) :=
        mul_le_mul_of_nonneg_left hHalf (by positivity)
      _ = Real.sqrt (N:ℝ) := by
        rw [←Real.rpow_add hNpos,Real.sqrt_eq_rpow]
        congr 1
        norm_num
  have hRlog : l^((P+1)+(M+5)) ≤ (R:ℝ) := by
    have he : (P+1)+(M+5) = P+2097158 := by simp only [M,Nat.add_assoc]
    rw [he]
    calc
      _ ≤ (⌊l^((P+2097158)+1)⌋₊:ℝ) := subhalf_floor_log_lower l _ hl
      _ ≤ (R:ℝ) := by
        exact_mod_cast Nat.floor_mono (by simpa only [Nat.add_assoc] using hLower)
  have hR : 2 ≤ R := by
    have hp : (2:ℝ) ≤ l^((P+1)+(M+5)) :=
      hl.trans (by simpa only [pow_one] using
        pow_le_pow_right₀ hl1 (show 1 ≤ (P+1)+(M+5) by omega))
    exact_mod_cast hp.trans hRlog
  obtain ⟨u,huN,hu⟩ := s.ownerAtom_in_family ho
  have huN' := huN.trans hs
  let i : {s : Row K b trim width ζ // N₀ ≤ s.N} := ⟨u,huN'.symm ▸ hN₀⟩
  obtain ⟨hU,hV,_,hTop,hMove,hUlow,hUhigh,hAlpha,_,hBeta⟩ := hSrc i
  change 1 ≤ u.atom.U at hU
  change 1 ≤ u.atom.V at hV
  change (1/T)*u.atom.scale ≤ (u.atom.residue.natAbs:ℝ) at hTop
  change (u.atom.residue.natAbs:ℝ) ≤ u.atom.scale^(1+κ) at hMove
  change u.atom.scale^(2*ζ) ≤ u.atom.U at hUlow
  change u.atom.U ≤ u.atom.scale^(1/3+ζ/2) at hUhigh
  change ∀ n ∈ u.atom.alphaCarrier, ‖u.atom.alpha n‖ ≤ 1 at hAlpha
  change ∀ m ∈ u.atom.betaCarrier, ‖u.atom.beta m‖ ≤ (m.divisors.card:ℝ)^11 at hBeta
  rw [u.atom_residue,Int.natAbs_natCast,huN',hu] at hTop hMove
  rw [hu] at hU hV hUlow hUhigh hAlpha hBeta
  have hUpper : d.scale ≤ T*(N:ℝ) := by
    have hq : d.scale/T ≤ N := by
      simpa only [one_div,div_eq_mul_inv,one_mul,mul_comm] using hTop
    simpa only [mul_comm] using (div_le_iff₀ hTpos).mp hq
  obtain ⟨huLow,hvLow⟩ := medium_lengths_lower d hNpos hU hV hκ hζ hζmax
    hMove hUlow hUhigh
  obtain ⟨haCarrier,hbCarrier,hZ,hEa,hEb,_hUN,hVN,hULow,hVLow,hUV⟩ :=
    actual_conductor_prefix_data d N T a hNpos hT hU hV hl hGrow
      huLow hvLow hUpper hAlpha hBeta
  have hDN (j : ℕ) (hj : j ∈ shellBank D R) : 2*dyadic j ≤ N :=
    (Nat.mul_le_mul_left 2 (mem_filter.mp hj).2.2.1).trans h2D
  have hsingle (j : ℕ) (hj : j ∈ shellBank D R) :
      2400*Z*l^5*((U:ℝ)*(V:ℝ)/(dyadic j:ℝ)+(U:ℝ)*Real.sqrt (V:ℝ)+
        (V:ℝ)*Real.sqrt (U:ℝ)+(dyadic j:ℝ)*Real.sqrt ((U:ℝ)*(V:ℝ))) ≤
      (2400*H^M)*(5*(9*T)*(N:ℝ)/l^(P+1)) := by
    obtain ⟨_,hd,hdD,hRd⟩ := mem_filter.mp hj
    have hdpos : (0:ℝ) < dyadic j := by exact_mod_cast (show 0 < dyadic j by omega)
    have hdl : l^((P+1)+(M+5)) ≤ 2*(dyadic j:ℝ) :=
      hRlog.trans (by exact_mod_cast hRd)
    have hhalf : (dyadic j:ℝ) ≤ Real.sqrt (N:ℝ)/l^((P+1)+(M+5)) := by
      have hh := (show (dyadic j:ℝ) ≤ D by exact_mod_cast hdD).trans hD
      simpa only [M,Nat.add_assoc] using hh
    have hh := hpay (U:ℝ) (V:ℝ) (dyadic j:ℝ)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) hdpos hULow hVLow hUV hhalf hdl
    rw [subhalf_shell_factor H l _ M]
    exact mul_le_mul_of_nonneg_left hh (by positivity)
  have hcard : ((shellBank D R).card:ℝ) ≤ 3*l := by
    have hc : (shellBank D R).card ≤ N.log2+1 := by
      calc
        _ ≤ D.log2+1 := (card_filter_le _ _).trans_eq (card_range _)
        _ ≤ _ := by have := log2_mono_of_le hDNat; omega
    exact (show ((shellBank D R).card:ℝ) ≤ ((N.log2+1:ℕ):ℝ) by
      exact_mod_cast hc).trans (log2_height_le (by omega) hl1)
  calc
    _ ≤ ∑ j ∈ shellBank D R,
        2400*Z*l^5*((U:ℝ)*(V:ℝ)/(dyadic j:ℝ)+(U:ℝ)*Real.sqrt (V:ℝ)+
          (V:ℝ)*Real.sqrt (U:ℝ)+(dyadic j:ℝ)*Real.sqrt ((U:ℝ)*(V:ℝ))) :=
      highDiscrepancy_sub_norm_sum_le_four_terms N Q R D U V d Z hR hRD haCarrier hbCarrier
        hZ hEa hEb hDN hVN hQN hl1
    _ ≤ ∑ _j ∈ shellBank D R, (2400*H^M)*(5*(9*T)*(N:ℝ)/l^(P+1)) :=
      sum_le_sum hsingle
    _ = ((shellBank D R).card:ℝ)*((2400*H^M)*(5*(9*T)*(N:ℝ)/l^(P+1))) := by simp
    _ ≤ (3*l)*((2400*H^M)*(5*(9*T)*(N:ℝ)/l^(P+1))) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := subhalf_shell_budget_cancel (2400*H^M) T (N:ℝ) l P hlpos.ne'

/-- Pay the original Above remainder's conductor band from N^(191/384)
to sqrt(N)/log(N)^(P+2097160), retaining its original physical cutoff.
The fixed moment, shell count and mode scalar cost exactly M+8 powers
of log. All constants and thresholds precede every actual row and tag. -/
theorem eventually_modeHighRemainderAbove_logHalfBand_logAccuracy
    (P K : ℕ) (hK : 2 ≤ K) {b trim width ζ κ : ℝ}
    (hwidth : 0 < width) (hζ : 0 < ζ) (hζmax : ζ ≤ 1/1000)
    (hκ : 0 < κ) (hgap : 1/(1+κ) < 1-trim-width) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (s : Row K b trim width ζ), s.N = N →
      ∀ (cap : ℕ) (w z tau L : ℝ) (keep : List ℕ → Bool) (tag : ℕ → List Bool),
        (∀ q ∈ P4AUpperTaggedBetaAttachment.support N cap w z,
          P4AUpperTaggedBetaAttachment.rho keep tag N cap w z tau L q ≠ 0 →
            (q:ℝ) ≤ (N:ℝ)^(3/5:ℝ)) →
        ‖modeHighRemainderAbove ⌊(N:ℝ)^(191/384:ℝ)⌋₊
            ⌊(N:ℝ)^(191/384:ℝ)⌋₊ s cap w z tau L keep tag -
          modeHighRemainderAbove
            ⌊Real.sqrt (N:ℝ)/Real.log (N:ℝ)^(P+2097160)⌋₊
            ⌊(N:ℝ)^(191/384:ℝ)⌋₊ s cap w z tau L keep tag‖ ≤
          C*(N:ℝ)/Real.log (N:ℝ)^P := by
  obtain ⟨C,hC,hOwner⟩ := eventually_owner_logHalfBand
    (P+2) K hK (b := b) hwidth hζ hζmax hκ hgap
  refine ⟨36*13*C,by positivity,?_⟩
  filter_upwards [hOwner,eventually_ge_atTop (2:ℕ),eventually_one_le_nat_log]
    with N hOwner hN hl1
  intro s hs cap w z tau L keep tag hCap
  let l := Real.log (N:ℝ)
  let D := ⌊(N:ℝ)^(191/384:ℝ)⌋₊
  let H := ⌊Real.sqrt (N:ℝ)/l^(P+2097160)⌋₊
  let Q := ⌊(N:ℝ)^(3/5:ℝ)⌋₊
  have hl : 0 < l := zero_lt_one.trans_le hl1
  have hCap' : ∀ q ∈ P4AUpperTaggedBetaAttachment.support s.N cap w z,
      P4AUpperTaggedBetaAttachment.rho keep tag s.N cap w z tau L q ≠ 0 → q ≤ Q := by
    intro q hq hqρ
    rw [hs] at hq hqρ
    exact Nat.le_floor (hCap q hq hqρ)
  have hsum :
      (∑ owner ∈ s.ownerBank,
        ∑ q ∈ Icc 1 Q,
          ‖highDiscrepancy D N (s.ownerAtom owner) q -
            highDiscrepancy H N (s.ownerAtom owner) q‖) ≤ 13*(C*N/l^(P+2)) := by
    calc
      _ ≤ ∑ owner ∈ s.ownerBank, C*N/l^(P+2) := by
        apply sum_le_sum
        intro owner ho
        simpa only [Nat.add_assoc] using hOwner s hs owner ho
      _ = (s.ownerBank.card:ℝ)*(C*N/l^(P+2)) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by exact_mod_cast s.ownerBank_card) (by positivity)
  have hsc := modeScalar_norm_le_log_sq s (hs.symm ▸ hN) (hs.symm ▸ hl1)
  rw [hs] at hsc
  have hPool := modeHighRemainderAbove_sub_conductor_le_pool
    D H D Q s cap w z tau L keep tag hCap'
  rw [hs] at hPool
  calc
    _ ≤ ‖s.modeScalar‖ * ∑ owner ∈ s.ownerBank,
        ∑ q ∈ Icc 1 Q,
          ‖highDiscrepancy D N (s.ownerAtom owner) q -
            highDiscrepancy H N (s.ownerAtom owner) q‖ := hPool
    _ ≤ ‖s.modeScalar‖ * (13*(C*N/l^(P+2))) :=
      mul_le_mul_of_nonneg_left hsum (norm_nonneg _)
    _ ≤ (36*l^2)*(13*(C*N/l^(P+2))) :=
      mul_le_mul_of_nonneg_right hsc (by positivity)
    _ = _ := low_mode_budget_cancel C (N:ℝ) l P hl.ne'

end
end ImbalancedChen.P3BActualTaggedSmoothRemainder
