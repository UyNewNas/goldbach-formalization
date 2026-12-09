import ImbalancedChen.P3BActualFarLowBetaCofactorBDH
namespace ImbalancedChen.P3BActualTaggedSmoothRemainder
noncomputable section
open Classical Finset Part3 Part3.M001
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped BigOperators
open private finiteCarrier tau from ImbalancedChen.P3BM001FiniteZeroFrequency

/-- Fix the physical cofactor before summing the centered divisor.
This is the finite Cauchy transfer for the BDH-admissible band, with
the actual near loss paid separately and no changed beta cutoff. -/
theorem lowBetaFarCentered_cofactor_band_le
    (N k S H W : ℕ) (d : MediumAtom) (T : ℝ)
    (hT : 0 < T) (hH : 1 ≤ H) (hV : 1 ≤ d.V) (hHV : (H:ℝ) ≤ d.V) :
    (∑ e ∈ (Icc 1 H).filter (fun e => S < e ∧ N.Coprime (e*k)),
      (e.divisors.card:ℝ)*‖lowBetaFarCentered N (e*k) e W d T‖) ≤
      T * (Real.sqrt (∑ e ∈ Icc 1 H, centeredEnergy d.alphaCarrier d.alpha e k) *
        Real.sqrt (6*d.V^2*(1+Real.log (H:ℝ))^4)) +
      2*(∑ m ∈ d.betaCarrier, ∑ n ∈ d.alphaCarrier with Nat.dist (n*m) N ≤ W,
        ‖d.alpha n‖*‖lowBeta d T m‖) * ((H:ℝ)*(1+Real.log (H:ℝ))) := by
  let I := Icc 1 H
  let J := I.filter (fun e => S < e ∧ N.Coprime (e*k))
  let a (e : ℕ) := centeredEnergy d.alphaCarrier d.alpha e k
  let b (e : ℕ) := centeredEnergy d.betaCarrier (fun m => lowBeta d T m / (T:ℂ)) e k
  let M : ℝ := ∑ m ∈ d.betaCarrier, ∑ n ∈ d.alphaCarrier with Nat.dist (n*m) N ≤ W,
    ‖d.alpha n‖*‖lowBeta d T m‖
  have ha (e : ℕ) : 0 ≤ a e := sum_nonneg fun _ _ => sq_nonneg _
  have hb (e : ℕ) : 0 ≤ b e := sum_nonneg fun _ _ => sq_nonneg _
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hnorm (m : ℕ) (_hm : m ∈ d.betaCarrier) :
      ‖lowBeta d T m / (T:ℂ)‖ ≤ 1 := by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hT]
    apply (div_le_iff₀ hT).mpr
    unfold lowBeta
    split_ifs with h
    · simpa only [norm_zero,one_mul] using hT.le
    · simpa only [one_mul] using le_of_not_gt h
  have hI : Ioc 0 H = I := by ext n; simp only [I,mem_Ioc,mem_Icc]; omega
  have hbeta : (∑ e ∈ I, (e.divisors.card:ℝ)^2 * b e) ≤
        6*d.V^2*(1+Real.log (H:ℝ))^4 := by
    have h := centeredEnergy_divisorMoment_le d.V (H:ℝ) d.betaCarrier
      (fun m => lowBeta d T m / (T:ℂ)) hV (by exact_mod_cast hH) hHV
      (by intro n hn; exact hn) hnorm k 2
    rw [Nat.floor_natCast,hI] at h
    simpa only [tau,b,Nat.reducePow] using h
  have hcs := sum_mul_sq_le_sq_mul_sq I (fun e => Real.sqrt (a e))
    (fun e => (e.divisors.card:ℝ)*Real.sqrt (b e))
  have hleft : 0 ≤ ∑ e ∈ I, Real.sqrt (a e)*((e.divisors.card:ℝ)*Real.sqrt (b e)) :=
    sum_nonneg fun _ _ => by positivity
  have hcross := Real.sqrt_le_sqrt hcs
  rw [Real.sqrt_sq hleft] at hcross
  simp only [mul_pow,Real.sq_sqrt (ha _),Real.sq_sqrt (hb _)] at hcross
  have hcs' : (∑ e ∈ I, (e.divisors.card:ℝ)*(Real.sqrt (a e)*Real.sqrt (b e))) ≤
      Real.sqrt (∑ e ∈ I, a e)*Real.sqrt (6*d.V^2*(1+Real.log (H:ℝ))^4) := by
    have hs : (∑ e ∈ I, a e) ≥ 0 := sum_nonneg fun e _ => ha e
    have hcross' : (∑ e ∈ I, Real.sqrt (a e)*((e.divisors.card:ℝ)*Real.sqrt (b e))) ≤
      Real.sqrt (∑ e ∈ I, a e)*Real.sqrt (6*d.V^2*(1+Real.log (H:ℝ))^4) := by
      rw [Real.sqrt_mul hs] at hcross
      exact hcross.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hbeta) (by positivity))
    refine le_trans (le_of_eq (sum_congr rfl (fun _ _ => by ring))) hcross'
  have hmass : (∑ e ∈ I, (e.divisors.card:ℝ)) ≤ (H:ℝ)*(1+Real.log (H:ℝ)) := by
    rw [←hI]
    simpa only [Nat.floor_natCast,fouvryTau_two,Nat.reduceSub,pow_one] using
      sum_fouvryTau_le_real (k:=2) (by norm_num) (x:=(H:ℝ)) (by exact_mod_cast hH)
  change (∑ e ∈ J, _) ≤ _
  calc
    _ ≤ ∑ e ∈ J, (e.divisors.card:ℝ)*(T*(Real.sqrt (a e)*Real.sqrt (b e))+2*M) := by
      apply sum_le_sum
      intro e he
      have he0 := (mem_Icc.mp (mem_filter.mp he).1).1
      have hN := (mem_filter.mp he).2.2
      exact mul_le_mul_of_nonneg_left
        (lowBetaFarCentered_cofactor_energy_le N e k W d T he0 hN hT) (by positivity)
    _ ≤ ∑ e ∈ I, (e.divisors.card:ℝ)*(T*(Real.sqrt (a e)*Real.sqrt (b e))+2*M) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ = T*(∑ e ∈ I, (e.divisors.card:ℝ)*(Real.sqrt (a e)*Real.sqrt (b e))) +
          (2*M)*(∑ e ∈ I, (e.divisors.card:ℝ)) := by
      calc
        _ = ∑ e ∈ I, (T*((e.divisors.card:ℝ)*(Real.sqrt (a e)*Real.sqrt (b e))) +
            (2*M)*(e.divisors.card:ℝ)) := by
          apply sum_congr rfl
          intro e _
          ring
        _ = _ := by rw [sum_add_distrib, ←mul_sum, ←mul_sum]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hcs' hT.le)
      (mul_le_mul_of_nonneg_left hmass (by positivity))

end
end ImbalancedChen.P3BActualTaggedSmoothRemainder
