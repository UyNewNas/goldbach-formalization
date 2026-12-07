import ImbalancedChen.P3BActualTaggedLowConductor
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

private theorem low_sw_rescale (C U t k l x : ℝ) (A : ℕ)
    (h : 0 ≤ C*U*t) (hl : 0<l) (hx : 0<x) (hmove : l ≤ k*x) :
    C*U*t/x^A ≤ (C*k^A*U/l^A)*t := by
  rw [div_mul_eq_mul_div]
  apply (div_le_div_iff₀ (pow_pos hx _) (pow_pos hl _)).mpr
  have hp := pow_le_pow_left₀ hl.le hmove A
  rw [mul_pow] at hp
  calc
    _ ≤ (C*U*t)*(k^A*x^A) := mul_le_mul_of_nonneg_left hp h
    _ = _ := by ac_rfl

private theorem low_budget_cancel (C U V k H l : ℝ) (B M P : ℕ)
    (hl : l ≠ 0) :
    ((l^B)^3*(C*k^(B*3+M+4+(P+2))*U/l^(B*3+M+4+(P+2)))*
      ((2*V)*(H*l)^M))*(2*l)^4 =
    (32*C*k^(B*3+M+4+(P+2))*H^M)*(U*V)/l^(P+2) := by
  rw [mul_pow H l M, mul_pow (2:ℝ) l 4]
  have hp : l^(B*3+M+4+(P+2)) = (l^B)^3*l^M*l^4*l^(P+2) := by
    simp only [pow_add,pow_mul]
  generalize hk : k^(B*3+M+4+(P+2)) = ck
  generalize hh : H^M = hM
  rw [hp]
  generalize hb : l^B = lb
  generalize hm : l^M = lm
  generalize h4 : l^4 = l4
  generalize hP : l^(P+2) = lp
  have hb' : lb ≠ 0 := hb ▸ pow_ne_zero _ hl
  have hm' : lm ≠ 0 := hm ▸ pow_ne_zero _ hl
  have h4' : l4 ≠ 0 := h4 ▸ pow_ne_zero _ hl
  have hp' : lp ≠ 0 := hP ▸ pow_ne_zero _ hl
  field_simp [hb',hm',h4',hp']
  ring

/-- Pay the existing mode scalar only after the owner estimate. Keeping the
owner constant as a parameter prevents expansion of its fixed divisor power. -/
private theorem low_mode_budget_cancel (C n l : ℝ) (P : ℕ) (hl : l ≠ 0) :
    (36*l^2)*(13*(C*n/l^(P+2))) = (36*13*C)*n/l^P := by
  rw [pow_add]
  generalize hP : l^P = lp
  have hp : lp ≠ 0 := hP ▸ pow_ne_zero _ hl
  field_simp [hl, hp]

set_option maxHeartbeats 400000 in
/-- The complete small-conductor part of the actual unpaid owner bank
has arbitrary logarithmic accuracy. The cutoff exponent is fixed before
requesting auxiliary SW accuracy. No Medium factorisation is assumed. -/
theorem eventually_modeLowRemainder_logAccuracy
    (P B K : ℕ) (hK : 2 ≤ K) {b trim width ζ κ : ℝ}
    (hwidth : 0 < width) (hζ : 0 < ζ) (hκ : 0 < κ)
    (hgap : 1/(1+κ) < 1-trim-width) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (s : Row K b trim width ζ), s.N = N →
      ∀ (cap : ℕ) (w z tau L : ℝ) (keep : List ℕ → Bool) (tag : ℕ → List Bool),
        let Q := P4AUpperTaggedBetaAttachment.support N cap w z
        let ρ := P4AUpperTaggedBetaAttachment.rho keep tag N cap w z tau L
        (∀ q ∈ Q, ρ q ≠ 0 → (q:ℝ) ≤ (N:ℝ)^(3/5:ℝ)) →
        ‖modeLowRemainder ⌊Real.log (N:ℝ)^B⌋₊ s cap w z tau L keep tag‖ ≤
          D*(N:ℝ)/Real.log (N:ℝ)^P := by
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
  refine ⟨36*13*C₁, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop N₀, eventually_ge_atTop (2:ℕ),
    eventually_one_le_nat_log,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (x₀^(1+κ)))] with N hN₀ hN hl1 hLarge
  intro s hs cap w z tau L keep tag Q ρ hCap
  let l := Real.log (N:ℝ)
  let R := ⌊l^B⌋₊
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
      (∑ q ∈ S, ‖lowDiscrepancy R N (s.ownerAtom owner) q‖) ≤
        C₁*(N:ℝ)/l^(P+2) := by
    let d := s.ownerAtom owner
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
      exact h.trans (low_sw_rescale C d.U (k.divisors.card:ℝ) (1+κ) l
        (Real.log d.scale) A
        (mul_nonneg (mul_nonneg hC.le hUn) (Nat.cast_nonneg _)) hl hlogx hLogMove)
    have hpool := lowDiscrepancy_pool_le R N N d (by omega) S hS hE hSWd
    have hmass := betaMass_le d hV hBeta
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
  let err (owner : P5Z.HBRightClosedDyadicRoles.Block) :=
    ∑ key ∈ highCells keep tag N cap w z tau \
      physicalEligibleCells N cap w z tau L ζ (s.ownerAtom owner) keep tag,
      lowCellError R N cap w z tau L ζ tag key (s.ownerAtom owner)
  have hsum : ‖∑ owner ∈ s.ownerBank, err owner‖ ≤ 13*(C₁*N/l^(P+2)) := by
    calc
      _ ≤ ∑ owner ∈ s.ownerBank, C₁*N/l^(P+2) := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun owner ho => ?_)
        exact (lowOwner_le_active_pool R N cap w z tau L ζ (s.ownerAtom owner) keep tag).trans (howner owner ho)
      _ = (s.ownerBank.card:ℝ)*(C₁*N/l^(P+2)) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast s.ownerBank_card) (by positivity)
  have hsc := modeScalar_norm_le_log_sq s (hs.symm ▸ hN) (hs.symm ▸ hl1)
  rw [hs] at hsc
  unfold modeLowRemainder
  simp only [hs]
  change ‖s.modeScalar * ∑ owner ∈ s.ownerBank, err owner‖ ≤ _
  rw [norm_mul]
  calc
    _ ≤ (36*l^2)*(13*(C₁*N/l^(P+2))) := mul_le_mul hsc hsum (norm_nonneg _) (by positivity)
    _ = _ := low_mode_budget_cancel C₁ (N:ℝ) l P hl.ne'


end
end ImbalancedChen.P3BActualTaggedSmoothRemainder

