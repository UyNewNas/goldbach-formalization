import ImbalancedChen.P3BActualTwoLongShortPower
import ImbalancedChen.P3BSharpTwoLongReserve
import ImbalancedChen.Part3RoughAuxiliarySWChartBudget
import Batteries.Tactic.OpenPrivate

/-! Normalized actual long-role profiles, discrete Mellin variation and
the original chart rough cutoff. No smoothing of the right-closed
arithmetic carrier or replacement of the roughness projector. -/
namespace ImbalancedChen.P3BActualTwoLongProfile
noncomputable section
open Classical Finset Filter Part3 P4B
open scoped BigOperators Topology
open P3BActualTwoLongFibres P3BActualMediumRoleProfile
open P3BActualSmoothBlockOrders P3BActualSmoothFourierInsertion
open P3BActualSmoothChartPartition P3BActualSmoothRoughCutoff
open P3BSharpTwoLongMellin
open P5Z.ActualRoughHeathBrownWords P5Z.HBRightClosedDyadicRoles
open P5Z.ActualHBDyadicProductWindow
open AnalyticNumberTheory.Mertens
open private sampled_complex_variation_le from ImbalancedChen.Part3RoughAuxiliarySWChartBudget
open private weighted_nonzero_parts chartWeight_ne_zero_geometry from ImbalancedChen.P3BActualSmoothCarrierWidening
open private nonzero_chart_coordinate_bounds from ImbalancedChen.P3BActualSmoothRoughCutoff

def longProfile (k : ℕ) (r : Role) (eta : ℝ) (n : ℕ) : ℂ :=
  (roleProfile ((2^k:ℕ):ℝ) r (n:ℝ):ℂ) * (n:ℂ)^(Complex.I*(eta:ℂ))

theorem longProfile_norm_le_one (k : ℕ) (r : Role) (eta : ℝ)
    (hU : (1:ℝ) < ((2^k:ℕ):ℝ)) :
    ∀ n ∈ Ioc (2^k) (2^(k+1)), ‖longProfile k r eta n‖ ≤ 1 := by
  intro n hn
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hn
  have hlo : ((2^k:ℕ):ℝ) ≤ (n:ℝ) := by exact_mod_cast hl.le
  have hhi : (n:ℝ) ≤ 2*((2^k:ℕ):ℝ) := by
    have h : (n:ℝ) ≤ ((2^(k+1):ℕ):ℝ) := by exact_mod_cast hu
    simpa only [pow_succ, Nat.cast_mul, Nat.cast_ofNat, mul_comm] using h
  have hp := roleProfile_mem_Icc hU ⟨hlo,hhi⟩ r
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  have hm : ‖(n:ℂ)^(Complex.I*(eta:ℂ))‖ = 1 := by
    simpa using Complex.norm_cpow_eq_rpow_re_of_pos hn' (Complex.I*(eta:ℂ))
  rw [longProfile, norm_mul, hm, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hp.1]
  exact hp.2

/-- The actual normalized long profile has the same endpoint-variation
factor used by the sharp Abel proof, with only one Mellin loss. -/
theorem longProfile_intervalVariation_le (k : ℕ) (r : Role) (eta : ℝ)
    (hU : (1:ℝ) < ((2^k:ℕ):ℝ)) :
    intervalVariation (2^k) (2^(k+1)) (longProfile k r eta) ≤ 2+|eta| := by
  let U : ℕ := 2^k
  let H : ℕ := 2^(k+1)
  let f (x : ℝ) : ℂ := (roleProfile (U:ℝ) r x : ℂ)
  have hUpos : 0<U := Nat.pow_pos (by decide)
  have hUone : 1≤U := hUpos
  have hH : H=2*U := by simp [H,U,pow_succ,mul_comm]
  have hUH : U<H := by omega
  have hHi : H≤2*(U+1) := by omega
  have hcast : (H:ℝ) ≤ 2*(U:ℝ) := by exact_mod_cast (show H≤2*U by omega)
  have hleft : (U:ℝ) ≤ ((U+1:ℕ):ℝ) := by exact_mod_cast Nat.le_succ U
  have hv : eVariationOn f (Set.Icc (U:ℝ) (2*(U:ℝ))) ≤ ENNReal.ofReal 1 :=
    roleProfile_variation_le hU r
  have hs := sampled_complex_variation_le hleft hcast zero_le_one hv
  have hfn : ∀ n ∈ Ioc U H, ‖f (n:ℝ)‖ ≤ 1 := by
    intro n hn
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hn
    have hlow : (U:ℝ) ≤ n := by exact_mod_cast hl.le
    have hhigh : (n:ℝ) ≤ 2*(U:ℝ) := (Nat.cast_le.mpr hu).trans hcast
    have hp := roleProfile_mem_Icc hU ⟨hlow,hhigh⟩ r
    rw [show f (n:ℝ) = (roleProfile (U:ℝ) r (n:ℝ):ℂ) from rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp.1]
    exact hp.2
  have hm := roughMellin_profile_variation_le (fun n => f (n:ℝ)) eta hUone hUH hHi hfn
  change intervalVariation U H (fun n => f (n:ℝ)*(n:ℂ)^(Complex.I*(eta:ℂ))) ≤ _
  exact hm.trans (by linarith only [hs])

/-- Taking the floor of the real rough cutoff preserves the literal
integer prime projector, including the strict cutoff endpoint. -/
theorem roughOneSlot_eq_brun_floor (z : ℝ) (hz : 0≤z) (n : ℕ) :
    roughOneSlot z n = (brunRoughIndicator (primesUpTo (Nat.floor z)) n : ℂ) := by
  rw [brunRoughIndicator_primesUpTo_eq_roughOneSlot]
  have he : (∀ p : ℕ, p.Prime → p ∣ n → z < (p:ℝ)) ↔
      (∀ p : ℕ, p.Prime → p ∣ n → ((Nat.floor z:ℕ):ℝ) < (p:ℝ)) := by
    constructor
    · intro h p hp hd
      exact (Nat.floor_le hz).trans_lt (h p hp hd)
    · intro h p hp hd
      by_contra hn
      have hle := (Nat.le_floor_iff hz).mpr (le_of_not_gt hn)
      exact (not_lt_of_ge (Nat.cast_le.mpr hle)) (h p hp hd)
  simp only [roughOneSlot, he]

/-- The selected long occurrence is exactly its positive scalar times
the normalized log/one Mellin profile times the original rough mask. -/
theorem selectedLongCoefficient_eq_profile
    (z y eta : ℝ) (hz : 0≤z) (o : Fin 3) (row : List Block)
    (hlen : row.length=2*(o.val+1)) (i : Fin row.length) (k : ℕ)
    (hb : row[i.val]'i.isLt = .dyadic k)
    (hU : (1:ℝ) < ((2^k:ℕ):ℝ))
    (r : Role) (hrEq : (roles o.val)[i.val]'(by rw [roles_length,←hlen]; exact i.isLt) = r)
    (hr : r = .one ∨ r = .logarithm)
    (n : ℕ) (hn : n∈Ioc (2^k) (2^(k+1))) :
    selectedLongCoefficient z y eta o row hlen i n =
      (roleScalar ((2^k:ℕ):ℝ) r : ℂ) * longProfile k r eta n *
        (brunRoughIndicator (primesUpTo (Nat.floor z)) n : ℂ) := by
  have hOwn : Owns (.dyadic k) n := hn |> mem_Ioc.mp
  have hne : r ≠ .mobius := by rcases hr with h|h <;> simp [h]
  have hm : n∈roleCarrier k y r := mem_roleCarrier.mpr ⟨hOwn,fun he => (hne he).elim⟩
  unfold selectedLongCoefficient
  rw [hrEq,hb,blockValue_eq_roleCarrier_mul_coefficient z y r k n hU,if_pos hm]
  simp only [roleCoefficient,if_neg hne,longProfile]
  rw [roughOneSlot_eq_brun_floor z hz n]
  ring

theorem longRoleScalar_le_log (N k : ℕ) (r : Role)
    (hU : (1:ℝ)<((2^k:ℕ):ℝ)) (hcap : 2^k≤N) (hlog : 1≤Real.log (N:ℝ)) :
    roleScalar ((2^k:ℕ):ℝ) r ≤ 2*Real.log (N:ℝ) := by
  cases r with
  | one => change 1≤_; linarith
  | mobius => change 1≤_; linarith
  | logarithm =>
    have hcap' : ((2^k:ℕ):ℝ) ≤ (N:ℝ) := by exact_mod_cast hcap
    have hn : (0:ℝ)<N := (zero_lt_one.trans hU).trans_le hcap'
    change Real.log (2*((2^k:ℕ):ℝ)) ≤ _
    rw [Real.log_mul (by norm_num) (by linarith only [hU])]
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    have h := Real.log_le_log (zero_lt_one.trans hU) hcap'
    linarith only [h2,h,hlog]

/-- At one target threshold the literal chart cutoff can be inserted in
the sharp Brun proof at the global target, with no modification to z. -/
theorem eventually_occupied_chartRoughness_brun_budget
    (K : ℕ) {b kappa width a : ℝ} (hb : 0<b) (ha : 0<a)
    (hwidth : 0<width)
    (hgap : 2*width ≤ P4BOuterRampRoughness.baseline b kappa-a) :
    ∀ᶠ N : ℕ in atTop, ∀ j : Fin 2 → ℕ, ∀ t : Fin 2 → Fin (N+1),
      chartWeight b kappa width N j t ≠ 0 →
        1 ≤ Nat.floor (chartRoughness K j) ∧
        ((Nat.floor (chartRoughness K j):ℕ):ℝ) ≤
          (N:ℝ)^(2/(Real.log (Real.log (N:ℝ)))^3) := by
  let C : ℝ := (2:ℝ)^(6*K+2)*16*Real.exp width
  have hLow : ∀ᶠ N : ℕ in atTop, Real.exp (Real.exp 3) ≤ (N:ℝ)^a :=
    ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop _)
  have hHigh : ∀ᶠ N : ℕ in atTop, C*(N:ℝ) ≤ (N:ℝ)^2 := by
    simpa only [Real.rpow_one, Real.rpow_natCast] using
      (eventually_const_mul_rpow_le_rpow C (alpha:=1) (beta:=((2:ℕ):ℝ)) (by norm_num))
  have ht : Tendsto (fun n:ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hLow,hHigh,ht.eventually ((Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 1),
    eventually_ge_atTop (2:ℕ)] with N hLowN hHighN hLL hN
  intro j t hChart
  let v := (2:ℝ)^(6*K+2)*chartXplus j
  let p := primeTuplePoint N t
  let R (i:Fin 2) : ℝ := (2:ℝ)^j i
  obtain ⟨hp,hProfile,hProduct⟩ := chartWeight_ne_zero_geometry hN hwidth hChart
  have hPrime := smoothPrimeVariableProfile_nonzero_above_rpow hb ha hN hwidth hgap hp hProfile
  have hWin (i:Fin 2) : p i < 2*R i ∧ R i < 2*p i := nonzero_chart_coordinate_bounds hChart i
  have hR1 (i:Fin 2) : 1≤R i := one_le_pow₀ (by norm_num)
  have hR0 (i:Fin 2) : 0≤R i := zero_le_one.trans (hR1 i)
  have hLower : (N:ℝ)^a ≤ v := by
    calc
      _ ≤ 2*R 0 := ((hPrime 0).trans (hWin 0).1).le
      _ ≤ (2*R 0)*(2*R 1) := le_mul_of_one_le_right (by positivity) (by linarith only [hR1 1])
      _ ≤ v := by
        change (2*R 0)*(2*R 1) ≤ (2:ℝ)^(6*K+2)*((2*R 0)*(2*R 1))
        exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
  have hUpper : v ≤ C*(N:ℝ) := by
    have hCoord (i:Fin 2) : 2*R i ≤ 4*p i := by linarith only [(hWin i).2]
    have hRect : chartXplus j ≤ 16*(p 0*p 1) := by
      change (2*R 0)*(2*R 1) ≤ _
      calc
        _ ≤ (4*p 0)*(4*p 1) := mul_le_mul (hCoord 0) (hCoord 1) (mul_nonneg (by norm_num) (hR0 1)) (mul_nonneg (by norm_num) (hp 0).le)
        _ = _ := by ring
    calc
      v ≤ (2:ℝ)^(6*K+2)*(16*(p 0*p 1)) := mul_le_mul_of_nonneg_left hRect (by positivity)
      _ ≤ (2:ℝ)^(6*K+2)*(16*(Real.exp width*(N:ℝ))) := by gcongr
      _ = _ := by dsimp [C]; ring
  have hvLarge := hLowN.trans hLower
  have hv1 : 1≤v := (Real.one_lt_exp_iff.mpr (Real.exp_pos 3)).le.trans hvLarge
  let z := chartRoughness K j
  have hz1 : 1≤z := Real.one_le_rpow hv1 (by
    have hlog : Real.exp 3≤Real.log v := by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos (Real.exp 3)) hvLarge
    have hLLv : 3≤Real.log (Real.log v) := by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 3) hlog
    exact div_nonneg zero_le_one (pow_nonneg (by linarith only [hLLv]) 3))
  refine ⟨Nat.le_floor (by simpa using hz1),?_⟩
  have hx : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hx1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hLogN : 0<Real.log (N:ℝ) := Real.log_pos (by exact_mod_cast (show 1<N by omega))
  have hL : Real.log (Real.log (N:ℝ))≤Real.log (Real.log ((N:ℝ)^2)) := by
    apply Real.log_le_log hLogN
    rw [Real.log_pow]
    norm_num
    linarith
  change 1 ≤ Real.log (Real.log (N:ℝ)) at hLL
  have hpow : ((N:ℝ)^(2:ℕ)) ^ (1/(Real.log (Real.log ((N:ℝ)^2)))^3) ≤
      (N:ℝ)^(2/(Real.log (Real.log (N:ℝ)))^3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
    apply Real.rpow_le_rpow_of_exponent_le hx1
    norm_num only [Nat.cast_ofNat]
    rw [mul_one_div]
    apply div_le_div_of_nonneg_left (by norm_num)
    · exact pow_pos (by linarith only [hLL]) 3
    · simpa only [Real.rpow_ofNat] using pow_le_pow_left₀ (by linarith only [hLL]) hL 3
  exact (Nat.floor_le (zero_le_one.trans hz1)).trans
    ((roughCutoff_mono_of_exp_exp_three hvLarge (hUpper.trans hHighN)).trans hpow)

end
end ImbalancedChen.P3BActualTwoLongProfile

