import ImbalancedChen.P3BActualTaggedHighConductorShell
import ImbalancedChen.P3BActualTaggedConductorPrefix
import ImbalancedChen.P3BActualTaggedConductorBudget
import Batteries.Tactic.OpenPrivate

/-! Uniform below-half high-conductor payment for the original actual
owner. The physical modulus is at most N^(191/384); the original beta
coefficient and its fixed divisor order are retained throughout. -/
namespace ImbalancedChen.P3BActualTaggedSmoothRemainder

noncomputable section
open Classical Finset Filter Part3 Part3.M001
open scoped BigOperators Topology
open P3BActualMediumFamily P3BActualTaggedHighRank P3BActualTaggedGroupTensor
open P3BActualTaggedRegularMedium P3BActualTaggedRegularSum P3BActualTaggedUnitSlots
open P5Z.ActualCompactWeightedSlots P5Z.ActualComputedWLocalScale
open P3BSubhalfHighGlobal
open private log2_height_le log2_mono_of_le from ImbalancedChen.P3BSubhalfHighGlobal

/-- Fixed before requesting the low-conductor SW accuracy. The fixed
beta second-moment square-root cost is 2097152 logarithmic powers. -/
def subhalfConductorExponent (P : ℕ) : ℕ := P+2097159

private theorem subhalf_floor_log_lower (l : ℝ) (E : ℕ) (hl : 2 ≤ l) :
    l^E ≤ (⌊l^(E+1)⌋₊:ℝ) := by
  have hl1 : 1 ≤ l := by linarith
  have hp : 1 ≤ l^E := one_le_pow₀ hl1
  have hceil := Nat.ceil_lt_add_one (pow_nonneg (zero_le_one.trans hl1) E)
  have hc : (⌈l^E⌉₊:ℝ) ≤ l^(E+1) := by
    rw [pow_succ]
    have hm := mul_le_mul_of_nonneg_left hl (show 0 ≤ l^E by positivity)
    linarith only [hceil,hp,hm]
  exact (Nat.le_ceil (l^E)).trans (by exact_mod_cast Nat.le_floor hc)

private theorem subhalf_shell_factor (H l F : ℝ) (M : ℕ) :
    2400*(H^M*l^M)*l^5*F = (2400*H^M)*(l^(M+5)*F) := by
  rw [pow_add]
  ring

private theorem subhalf_shell_budget_cancel (C T n l : ℝ) (P : ℕ) (hl : l ≠ 0) :
    (3*l)*(C*(5*(9*T)*n/l^(P+1))) = (3*C*(5*(9*T)))*n/l^P := by
  rw [pow_succ]
  field_simp [hl]

set_option maxHeartbeats 600000 in
/-- Arbitrary logarithmic accuracy for the actual high-discrepancy pool
up to the original below-half exponent. All thresholds precede the row,
owner and physical modulus; no new analytic input is assumed. -/
theorem eventually_owner_highSubhalf_logAccuracy
    (P K : ℕ) (hK : 2 ≤ K) {b trim width ζ κ : ℝ}
    (hwidth : 0 < width) (hζ : 0 < ζ) (hζmax : ζ ≤ 1/1000) (hκ : 0 < κ)
    (hgap : 1/(1+κ) < 1-trim-width) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (s : Row K b trim width ζ), s.N = N →
      ∀ owner ∈ s.ownerBank,
        (∑ q ∈ Icc 1 ⌊(N:ℝ)^(191/384:ℝ)⌋₊,
          ‖highDiscrepancy ⌊Real.log (N:ℝ)^(subhalfConductorExponent P)⌋₊
            N (s.ownerAtom owner) q‖) ≤ D*(N:ℝ)/Real.log (N:ℝ)^P := by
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
  have hgapQ : ∀ᶠ N : ℕ in atTop, 2 ≤ (N:ℝ)^(1-191/384:ℝ) :=
    ((tendsto_rpow_atTop (show 0<(1-191/384:ℝ) by norm_num)).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop _)
  have hlog : ∀ᶠ N : ℕ in atTop, 2 ≤ Real.log (N:ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop _)
  refine ⟨3*(2400*H^M)*(5*(9*T)),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop N₀,eventually_ge_atTop (2:ℕ),
    hgrow,hgapQ,hlog,
    eventually_highConductor_logBudget (P+1) (M+5)
      (show 1 ≤ 9*T by linarith) ha]
    with N hN₀ hN hGrow hGap hl hpay
  intro s hs owner ho
  let l := Real.log (N:ℝ)
  let Q := ⌊(N:ℝ)^(191/384:ℝ)⌋₊
  let R := ⌊l^(subhalfConductorExponent P)⌋₊
  let d := s.ownerAtom owner
  let U := ⌈2*d.U⌉₊
  let V := ⌈2*d.V⌉₊
  let Z := H^M*l^M
  have hl1 : 1 ≤ l := by linarith only [hl]
  have hlpos : 0 < l := zero_lt_one.trans_le hl1
  have hNpos : (0:ℝ) < N := by positivity
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hQ : (Q:ℝ) ≤ (N:ℝ)^(191/384:ℝ) := Nat.floor_le (by positivity)
  have hQN : Q ≤ N := by
    exact_mod_cast hQ.trans (Real.rpow_le_self_of_one_le hN1 (by norm_num))
  have h2Q : 2*Q ≤ N := by
    have h := mul_le_mul hQ hGap (by norm_num) (by positivity)
    rw [←Real.rpow_add hNpos,
      show (191/384:ℝ)+(1-191/384)=1 by ring,Real.rpow_one] at h
    exact_mod_cast (show (2:ℝ)*Q ≤ N by simpa only [mul_comm] using h)
  have hR : 2 ≤ R := by
    apply Nat.le_floor
    have he : 1 ≤ subhalfConductorExponent P := by
      unfold subhalfConductorExponent
      omega
    exact hl.trans (by simpa only [pow_one] using pow_le_pow_right₀ hl1 he)
  have hRlog : l^((P+1)+(M+5)) ≤ (R:ℝ) := by
    have he : subhalfConductorExponent P = ((P+1)+(M+5))+1 := by
      simp only [subhalfConductorExponent,Nat.add_assoc,M]
    dsimp only [R]
    rw [he]
    exact subhalf_floor_log_lower l ((P+1)+(M+5)) hl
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
  have hDN (j : ℕ) (hj : j ∈ shellBank Q R) : 2*dyadic j ≤ N :=
    (Nat.mul_le_mul_left 2 (mem_filter.mp hj).2.2.1).trans h2Q
  have hsingle (j : ℕ) (hj : j ∈ shellBank Q R) :
      2400*Z*l^5*((U:ℝ)*(V:ℝ)/(dyadic j:ℝ)+(U:ℝ)*Real.sqrt (V:ℝ)+
        (V:ℝ)*Real.sqrt (U:ℝ)+(dyadic j:ℝ)*Real.sqrt ((U:ℝ)*(V:ℝ))) ≤
      (2400*H^M)*(5*(9*T)*(N:ℝ)/l^(P+1)) := by
    obtain ⟨_,hd,hdQ,hRd⟩ := mem_filter.mp hj
    have hdpos : (0:ℝ) < dyadic j := by exact_mod_cast (show 0 < dyadic j by omega)
    have hdl : l^((P+1)+(M+5)) ≤ 2*(dyadic j:ℝ) :=
      hRlog.trans (by exact_mod_cast hRd)
    have hh := hpay (U:ℝ) (V:ℝ) (Q:ℝ) (dyadic j:ℝ)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) hdpos
      hULow hVLow hUV (by exact_mod_cast hdQ) hQ hdl
    rw [subhalf_shell_factor H l _ M]
    exact mul_le_mul_of_nonneg_left hh (by positivity)
  have hcard : ((shellBank Q R).card:ℝ) ≤ 3*l := by
    have hc : (shellBank Q R).card ≤ N.log2+1 := by
      calc
        _ ≤ Q.log2+1 := (card_filter_le _ _).trans_eq (card_range _)
        _ ≤ _ := by have := log2_mono_of_le hQN; omega
    exact (show ((shellBank Q R).card:ℝ) ≤ ((N.log2+1:ℕ):ℝ) by
      exact_mod_cast hc).trans (log2_height_le hN hl1)
  calc
    _ ≤ ∑ j ∈ shellBank Q R,
        2400*Z*l^5*((U:ℝ)*(V:ℝ)/(dyadic j:ℝ)+(U:ℝ)*Real.sqrt (V:ℝ)+
          (V:ℝ)*Real.sqrt (U:ℝ)+(dyadic j:ℝ)*Real.sqrt ((U:ℝ)*(V:ℝ))) :=
      highDiscrepancy_norm_sum_le_four_terms N Q R U V d Z hR haCarrier hbCarrier
        hZ hEa hEb hDN hVN hQN hl1
    _ ≤ ∑ _j ∈ shellBank Q R, (2400*H^M)*(5*(9*T)*(N:ℝ)/l^(P+1)) :=
      sum_le_sum hsingle
    _ = ((shellBank Q R).card:ℝ)*((2400*H^M)*(5*(9*T)*(N:ℝ)/l^(P+1))) := by
      simp
    _ ≤ (3*l)*((2400*H^M)*(5*(9*T)*(N:ℝ)/l^(P+1))) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := subhalf_shell_budget_cancel (2400*H^M) T (N:ℝ) l P hlpos.ne'

end
end ImbalancedChen.P3BActualTaggedSmoothRemainder
