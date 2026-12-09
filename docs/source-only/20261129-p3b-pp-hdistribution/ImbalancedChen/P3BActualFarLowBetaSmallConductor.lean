import ImbalancedChen.P3BActualFarLowBetaConductorBand
import Batteries.Tactic.OpenPrivate

/-! Uniform small-conductor payment for the original F043 unpaid owner bank.
Reuse the accepted finite reduction and its actual auxiliary-SW supplier.
The large fixed divisor exponent is kept out of polynomial normalization. -/
namespace ImbalancedChen.P3BActualTaggedSmoothRemainder

noncomputable section
open Classical Finset Filter Part3 Part3.M001
open scoped BigOperators Topology
open P3BActualMediumFamily P3BActualTaggedHighRank P3BActualTaggedGroupTensor
open P3BActualTaggedRegularMedium P3BActualTaggedRegularSum P3BActualTaggedUnitSlots
open P5Z.ActualCompactWeightedSlots P5Z.ActualComputedWLocalScale
open private betaMass_le lowOwner_le_active_pool
  from ImbalancedChen.P3BActualTaggedLowConductor

open private low_sw_rescale low_budget_cancel from ImbalancedChen.P3BActualTaggedLowConductorUniform

set_option maxHeartbeats 400000 in
/-- Same original alpha SW and beta divisor bound after literal truncation.
The physical modulus pool is unchanged. -/
theorem eventually_owner_lowBeta_smallConductor
    (P B K : ℕ) (hK : 2 ≤ K) {b trim width ζ κ : ℝ}
    (hwidth : 0 < width) (hζ : 0 < ζ) (hκ : 0 < κ)
    (hgap : 1/(1+κ) < 1-trim-width) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (s : Row K b trim width ζ), s.N = N →
      ∀ owner ∈ s.ownerBank, ∀ Tbeta : ℝ,
        (∑ q ∈ Icc 1 N, ‖lowDiscrepancy ⌊Real.log (N:ℝ)^B⌋₊ N
          (lowBetaAtom (s.ownerAtom owner) Tbeta) q‖) ≤
          C*(N:ℝ)/Real.log (N:ℝ)^(P+2) := by
  let A : ℕ := B*3 + 2047 + 4 + (P+2)
  have hA : (0:ℝ) < A := by
    exact_mod_cast (show 0 < A by dsimp only [A]; omega)
  obtain ⟨N₀,hSW,hSrc⟩ := exists_actual_medium_family_nonmodulus_licences K hK
    (b := b) hwidth hκ hζ hgap
  obtain ⟨C,hC,x₀,hx₀,hUniform⟩ := hSW (A:ℝ) hA
  let T : ℝ := 2048*Real.exp width
  let H : ℝ := 2+|Real.log (2*T)|
  let C₁ := 32*C*(1+κ)^A*H^2047*T
  have hT : 0 < T := by dsimp [T]; positivity
  have hH : 0 < H := by dsimp [H]; positivity
  have hκ1 : 0 < 1+κ := add_pos zero_lt_one hκ
  have hC₁ : 0 < C₁ := by dsimp [C₁]; positivity
  refine ⟨C₁, hC₁, ?_⟩
  filter_upwards [eventually_ge_atTop N₀, eventually_ge_atTop (2:ℕ),
    eventually_one_le_nat_log,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (x₀^(1+κ)))] with N hN₀ hN hl1 hLarge
  intro s hs owner ho Tbeta
  let l := Real.log (N:ℝ)
  let R := ⌊l^B⌋₊
  let S := Icc 1 N
  have hl : 0 < l := zero_lt_one.trans_le hl1
  have hNpos : (0:ℝ) < N := by positivity
  have hS : S ⊆ Icc 1 N := Subset.rfl
  let d := lowBetaAtom (s.ownerAtom owner) Tbeta
  obtain ⟨u,huN,hu⟩ := s.ownerAtom_in_family ho
  have huN' := huN.trans hs
  let i : {s : Row K b trim width ζ // N₀ ≤ s.N} := ⟨u,huN'.symm ▸ hN₀⟩
  obtain ⟨hU,hV,_,hTop,hMove,_,_,_,_,hBeta⟩ := hSrc i
  change 1 ≤ u.atom.U at hU
  change 1 ≤ u.atom.V at hV
  change (1/T)*u.atom.scale ≤ (u.atom.residue.natAbs:ℝ) at hTop
  change (u.atom.residue.natAbs:ℝ) ≤ u.atom.scale^(1+κ) at hMove
  change ∀ m ∈ u.atom.betaCarrier, ‖u.atom.beta m‖ ≤ (m.divisors.card:ℝ)^11 at hBeta
  rw [u.atom_residue,Int.natAbs_natCast,huN',hu] at hTop hMove
  rw [hu] at hU hV hBeta
  have hBeta' := lowBetaAtom_beta_le (s.ownerAtom owner) Tbeta hBeta
  change (1/T)*d.scale ≤ (N:ℝ) at hTop
  change (N:ℝ) ≤ d.scale^(1+κ) at hMove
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
  have hSWd (k f a : ℕ) (hk : 0<k) (hf : 0<f) (_hfR : f≤R) (ha : a.Coprime f) :
      ‖d.auxSWError k f a‖ ≤ E*(k.divisors.card:ℝ) := by
    have h := hUniform i (by change x₀ ≤ u.atom.scale; rw [hu]; exact hx0)
      k f a hk hf ha
    change ‖u.atom.auxSWError k f a‖ ≤ C*u.atom.U*((k.divisors.card:ℝ)^1)/
      (Real.log u.atom.scale)^(A:ℝ) at h
    rw [hu,pow_one,Real.rpow_natCast] at h
    change ‖d.auxSWError k f a‖ ≤ C*d.U*(k.divisors.card:ℝ)/Real.log d.scale^A at h
    exact h.trans (low_sw_rescale C d.U (k.divisors.card:ℝ) (1+κ) l
      (Real.log d.scale) A
      (mul_nonneg (mul_nonneg hC.le hUn) (Nat.cast_nonneg _)) hl hlogx hLogMove)
  have hpool := lowDiscrepancy_pool_le R N N d (by omega) S hS hE hSWd
  have hmass := betaMass_le d hV hBeta'
  have hR : (R:ℝ) ≤ l^B := Nat.floor_le (pow_nonneg hl.le B)
  have h2V : 0 ≤ 2*d.V := mul_nonneg (by norm_num) hVn
  have hbeta : (∑ m ∈ d.betaCarrier, ‖d.beta m‖) ≤
      (2*d.V)*(H*l)^2047 := by
    exact hmass.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀
        (add_nonneg zero_le_one
          (Real.log_nonneg (by linarith only [hVd] : 1 ≤ 2*d.V)))
        hLogB _) h2V)
  calc
    _ ≤ ((R:ℝ)^3*E*(∑ m ∈ d.betaCarrier, ‖d.beta m‖))*(1+l)^4 := hpool
    _ ≤ ((l^B)^3*E*((2*d.V)*(H*l)^2047))*(2*l)^4 := by
      apply mul_le_mul _ (pow_le_pow_left₀ (by positivity) (by linarith only [hl1] : 1+l≤2*l) 4)
        (by positivity) (by positivity)
      apply mul_le_mul _ hbeta (sum_nonneg fun _ _ => norm_nonneg _) (by positivity)
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hR 3) hE
    _ = (32*C*(1+κ)^A*H^2047)*d.scale/l^(P+2) := by
      exact low_budget_cancel C d.U d.V (1+κ) H l B 2047 P hl.ne'
    _ ≤ _ := by
      dsimp only [C₁]
      rw [mul_assoc (32*C*(1+κ)^A*H^2047) T (N:ℝ)]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hUpper (by positivity)) (by positivity)

end
end ImbalancedChen.P3BActualTaggedSmoothRemainder
