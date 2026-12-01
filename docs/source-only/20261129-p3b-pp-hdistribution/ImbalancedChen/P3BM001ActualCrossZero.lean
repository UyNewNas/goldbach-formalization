import ImbalancedChen.P3BM001ActualCrossPoisson
import ImbalancedChen.P3BM001ActualMeanBudget

/-!
The Poisson zero coefficient uses the primitive density at `q*d*r`.
The common Gram coefficient uses the density at `q*d*r*s`. The extra
Euler factors are precisely the primes of the right rough label which
are absent from the left modulus.
-/

namespace ImbalancedChen.Part3.M001

noncomputable section
open Classical Finset MeasureTheory
open scoped BigOperators FourierTransform SchwartzMap

private abbrev density (n : ℕ) : ℝ := (Nat.totient n : ℝ) / (n : ℝ)

private theorem density_eq_prod {n : ℕ} (hn : n ≠ 0) :
    density n = ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
  have h : (n.totient : ℝ) = (n : ℝ) * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have h := congrArg (algebraMap ℚ ℝ) (Nat.totient_eq_mul_prod_factors n)
    simpa only [map_natCast, map_mul, map_sub, map_one, map_inv₀, map_prod] using h
  unfold density
  rw [h, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn)]

/-- Only the additional primes of s change the left primitive density. -/
theorem cross_totient_density_mul {n s : ℕ} (hn : n ≠ 0) (hs : s ≠ 0) :
    density (n * s) =
      density n * ∏ p ∈ s.primeFactors \ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
  rw [density_eq_prod (Nat.mul_ne_zero hn hs), density_eq_prod hn,
    Nat.primeFactors_mul hn hs, ← Finset.prod_union
      (Finset.disjoint_left.mpr fun p hp hpd => (mem_sdiff.mp hpd).2 hp),
    Finset.union_sdiff_self_eq_union]

private theorem one_sub_prod_bounds (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) :
    0 ≤ 1 - (∏ p ∈ S, (1 - (p : ℝ)⁻¹)) ∧
      1 - (∏ p ∈ S, (1 - (p : ℝ)⁻¹)) ≤ ∑ p ∈ S, (p : ℝ)⁻¹ := by
  have hinv (p : ℕ) (hp : p.Prime) : (p : ℝ)⁻¹ ≤ 1 := by
    exact inv_le_one_of_one_le₀ (by exact_mod_cast hp.one_lt.le)
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have hP := hS p (mem_insert_self _ _)
    have hsub : ∀ q ∈ S, q.Prime := fun q hq => hS q (mem_insert_of_mem hq)
    obtain ⟨htail, htailSum⟩ := ih hsub
    have hnonneg : 0 ≤ ∏ q ∈ S, (1 - (q : ℝ)⁻¹) :=
      prod_nonneg fun q hq => sub_nonneg.mpr (hinv q (hsub q hq))
    have hmul := mul_le_mul_of_nonneg_left (sub_nonneg.mp htail)
      (show 0 ≤ (p : ℝ)⁻¹ by positivity)
    rw [prod_insert hp, sum_insert hp]
    constructor
    · have hpro :=
        mul_le_mul (sub_le_self 1 (show 0 ≤ (p : ℝ)⁻¹ by positivity))
          (sub_nonneg.mp htail) hnonneg (zero_le_one : (0 : ℝ) ≤ 1)
      linarith
    · nlinarith only [hmul, htailSum]

/-- A rough label loses at most one inverse cut-off for each prime factor. -/
theorem cross_totient_density_drop {n s : ℕ} {z : ℝ}
    (hn : 0 < n) (hz : 0 < z) (hs : IsRough z s) :
    0 ≤ density n - density (n * s) ∧
      density n - density (n * s) ≤ (s.primeFactors.card : ℝ) / z := by
  let T := s.primeFactors \ n.primeFactors
  have hT : ∀ p ∈ T, p.Prime := fun _ hp =>
    Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1
  obtain ⟨hprod, hsum⟩ := one_sub_prod_bounds T hT
  have htail : (∑ p ∈ T, (p : ℝ)⁻¹) ≤ (s.primeFactors.card : ℝ) / z := by
    calc
      _ ≤ ∑ _p ∈ T, z⁻¹ := by
        apply sum_le_sum
        intro p hp
        exact (inv_le_inv₀ (by exact_mod_cast (hT p hp).pos : 0 < (p : ℝ)) hz).mpr
          (hs.2 p (hT p hp) (Nat.dvd_of_mem_primeFactors (mem_sdiff.mp hp).1)).le
      _ = (T.card : ℝ) / z := by simp [div_eq_mul_inv, nsmul_eq_mul]
      _ ≤ _ := div_le_div_of_nonneg_right
        (by exact_mod_cast card_le_card (sdiff_subset : T ⊆ s.primeFactors)) hz.le
  have hleft : density n ≤ 1 :=
    (div_le_one (by exact_mod_cast hn : (0 : ℝ) < n)).mpr (by exact_mod_cast Nat.totient_le n)
  have hleft₀ : 0 ≤ density n := by positivity
  rw [cross_totient_density_mul hn.ne' hs.1.ne']
  have hfactor : density n - density n * (∏ p ∈ T, (1 - (p : ℝ)⁻¹)) =
      density n * (1 - (∏ p ∈ T, (1 - (p : ℝ)⁻¹))) := by ring
  rw [hfactor]
  refine ⟨mul_nonneg hleft₀ hprod, ?_⟩
  exact (mul_le_of_le_one_left hprod hleft).trans (hsum.trans htail)

private theorem actual_cross_right_rough (a : MediumAtom) (d s : ℕ)
    (h : actualDispersionLambda a d s ≠ 0) :
    IsRough (a.scale ^ (1 / (Real.log (Real.log a.scale)) ^ 3)) s := by
  let z := a.scale ^ (1 / (Real.log (Real.log a.scale)) ^ 3)
  obtain ⟨_, _, ⟨u, v⟩, huv, _, _, hu, hv, _, _⟩ :=
    literalLambda_nonzero_factors a _ _ _ _ d s h
  have hprod : u * v = s := (Nat.mem_divisorsAntidiagonal.mp huv).1
  have hu' := actualRoughSupport_isRough z a.Q2 hu
  have hv' := actualRoughSupport_isRough z a.Q3 hv
  rw [← hprod]
  refine ⟨Nat.mul_pos hu'.1 hv'.1, fun p hp hd => ?_⟩
  rcases hp.dvd_mul.mp hd with hd | hd
  · exact hu'.2 p hp hd
  · exact hv'.2 p hp hd

private theorem right_prime_count_le_product_divisors {n s : ℕ}
    (hn : 0 < n) (hs : 0 < s) :
    s.primeFactors.card ≤ (n * s).divisors.card := by
  apply card_le_card
  intro p hp
  exact Nat.mem_divisors.mpr
    ⟨(Nat.dvd_of_mem_primeFactors hp).trans (dvd_mul_left _ _),
      (Nat.mul_pos hn hs).ne'⟩

/-- On the actual carriers the relative density loss can use the same
divisor weight as the already paid principal mean. -/
theorem actual_cross_zero_pair_norm_le (a : MediumAtom) (q d r s : ℕ)
    (hq : 0 < q) (hd : 0 < d) (hr : 0 < r) (hs : 0 < s)
    (hscale : 0 < a.scale) :
    let z := a.scale ^ (1 / (Real.log (Real.log a.scale)) ^ 3)
    ‖meanPairCoefficient a (actualDispersionLambda a) q d r s *
        ((density (q*d*r) - density (q*d*r*s) : ℝ) : ℂ)‖ ≤
      ‖meanPairCoefficient a (actualDispersionLambda a) q d r s‖ *
        (((q*d*r*s).divisors.card : ℝ) / z) := by
  intro z
  by_cases hzero : actualDispersionLambda a d s = 0
  · simp only [meanPairCoefficient, hzero, zero_mul, zero_div, star_zero, mul_zero, norm_zero,
      le_refl]
  · have hleft := Nat.mul_pos (Nat.mul_pos hq hd) hr
    have hz : 0 < z := Real.rpow_pos_of_pos hscale _
    obtain ⟨hδ, hle⟩ := cross_totient_density_drop hleft hz
      (actual_cross_right_rough a d s hzero)
    have hcd : (s.primeFactors.card : ℝ) ≤ ((q*d*r*s).divisors.card : ℝ) := by
      exact_mod_cast right_prime_count_le_product_divisors hleft hs
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hδ]
    exact mul_le_mul_of_nonneg_left
      (hle.trans (div_le_div_of_nonneg_right hcd hz.le)) (norm_nonneg _)

private theorem cutoff_cross_zero_mode (V : ℝ) (N : ℕ) :
    E1Finite.sameCutoffS2ZeroMode V N =
      (((V * ∫ t : ℝ, GevreyCutoff.cutoff t) / (N : ℝ) : ℝ) : ℂ) := by
  have hcutoff : (𝓕 GevreyCutoff.cutoffSchwartz) 0 =
      (((∫ t : ℝ, GevreyCutoff.cutoff t) : ℝ) : ℂ) := by
    rw [SchwartzMap.fourier_coe, Real.fourier_real_eq]
    have hreal (t : ℝ) :
        GevreyCutoff.cutoffSchwartz t = (GevreyCutoff.cutoff t : ℂ) := rfl
    simp [hreal, integral_complex_ofReal]
  rw [E1Finite.sameCutoffS2ZeroMode, E1Finite.profileS2ZeroMode, hcutoff]
  simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast]
  ring

private theorem cross_zero_pair (a : MediumAtom) (q d r s : ℕ)
    (hmod : 0 < q*d*r) :
    (∑ n ∈ a.alphaCarrier, ∑ n' ∈ a.alphaCarrier,
      if n.Coprime (q*d*r) ∧ n'.Coprime (q*d*s) then
        ((GevreyCutoff.cutoff ((q : ℝ) / a.Q1) : ℂ) *
          actualDispersionLambda a d r * star (actualDispersionLambda a d s) *
          a.alpha n * star (a.alpha n')) *
          E1Finite.sameCutoffS2ZeroMode a.V (q*d*r) / ((q*d*s).totient : ℂ)
      else 0) =
    (GevreyCutoff.cutoff ((q : ℝ) / a.Q1) : ℂ) *
      meanPairCoefficient a (actualDispersionLambda a) q d r s *
      ((a.V * (∫ t : ℝ, GevreyCutoff.cutoff t) * density (q*d*r) : ℝ) : ℂ) := by
  let c : ℂ := (GevreyCutoff.cutoff ((q : ℝ) / a.Q1) : ℂ) *
    actualDispersionLambda a d r * star (actualDispersionLambda a d s)
  let L (n : ℕ) : ℂ := if n.Coprime (q*d*r) then a.alpha n else 0
  let R (n' : ℕ) : ℂ := if n'.Coprime (q*d*s) then star (a.alpha n') else 0
  let Z := E1Finite.sameCutoffS2ZeroMode a.V (q*d*r)
  let T : ℂ := ((q*d*s).totient : ℂ)
  have hfold :
      (∑ n ∈ a.alphaCarrier, ∑ n' ∈ a.alphaCarrier, c * L n * R n' * Z / T) =
        c * (∑ n ∈ a.alphaCarrier, L n) * (∑ n' ∈ a.alphaCarrier, R n') * Z / T := by
    symm
    rw [show c * (∑ n ∈ a.alphaCarrier, L n) = ∑ n ∈ a.alphaCarrier, c * L n from mul_sum ..,
      sum_mul, sum_mul, sum_div]
    apply sum_congr rfl
    intro n _
    rw [mul_sum, sum_mul, sum_div]
  have hL : (∑ n ∈ a.alphaCarrier, L n) = mass a.alphaCarrier a.alpha (q*d) r := rfl
  have hR : (∑ n' ∈ a.alphaCarrier, R n') = star (mass a.alphaCarrier a.alpha (q*d) s) := by
    simp only [R, mass, star_sum]
    apply sum_congr rfl
    intro n' _
    by_cases hn' : n'.Coprime (q*d*s)
    · simp only [if_pos hn']
    · simp only [if_neg hn', star_zero]
  calc
    _ = ∑ n ∈ a.alphaCarrier, ∑ n' ∈ a.alphaCarrier, c * L n * R n' * Z / T := by
      apply sum_congr rfl
      intro n _
      apply sum_congr rfl
      intro n' _
      by_cases hn : n.Coprime (q*d*r)
      · by_cases hn' : n'.Coprime (q*d*s)
        · simp only [if_pos (And.intro hn hn'), if_pos hn, if_pos hn', c, L, R, Z, T]
        · have hbad : ¬(n.Coprime (q*d*r) ∧ n'.Coprime (q*d*s)) := fun h => hn' h.2
          simp only [if_neg hbad, R, if_neg hn', mul_zero, zero_mul, zero_div]
      · have hbad : ¬(n.Coprime (q*d*r) ∧ n'.Coprime (q*d*s)) := fun h => hn h.1
        simp only [if_neg hbad, L, if_neg hn, mul_zero, zero_mul, zero_div]
    _ = _ := by
      rw [hfold, hL, hR]
      dsimp only [c, Z, T]
      rw [cutoff_cross_zero_mode]
      have hphi : ((q*d*r).totient : ℂ) ≠ 0 := by
        exact_mod_cast (Nat.totient_pos.mpr hmod).ne'
      simp only [meanPairCoefficient, Complex.ofReal_div, Complex.ofReal_mul,
        Complex.ofReal_natCast, star_div₀, star_mul, star_natCast]
      field_simp [hphi]

/-- The zero term of the restored Gevrey block on the ordered physical
labels, with its exact cutoff mass and left primitive density. -/
theorem actualCrossZero_eq_density (a : MediumAtom) (j k : ℕ) (hQ : 1 ≤ a.Q1) :
    (∑ d ∈ dyadicCarrier j, E1Finite.physicalSameCutoffS2ZeroFixedD
      (smoothMajorantCarrier a.Q1) (dyadicCarrier k) a.alphaCarrier d a.residue a.V
      (fun q => GevreyCutoff.cutoff ((q : ℝ) / a.Q1)) (actualDispersionLambda a d) a.alpha) =
    ∑ q ∈ primitiveSmoothMajorantCarrier a, ∑ d ∈ dyadicCarrier j,
      ∑ r ∈ dyadicCarrier k, ∑ s ∈ dyadicCarrier k,
        (GevreyCutoff.cutoff ((q : ℝ) / a.Q1) : ℂ) *
          meanPairCoefficient a (actualDispersionLambda a) q d r s *
          ((a.V * (∫ t : ℝ, GevreyCutoff.cutoff t) * density (q*d*r) : ℝ) : ℂ) := by
  unfold E1Finite.physicalSameCutoffS2ZeroFixedD
  rw [E1Finite.primitive_eq_filter]
  change (∑ d ∈ dyadicCarrier j, ∑ q ∈ primitiveSmoothMajorantCarrier a, _) = _
  rw [sum_comm (s := dyadicCarrier j) (t := primitiveSmoothMajorantCarrier a)]
  apply sum_congr rfl
  intro q hq
  apply sum_congr rfl
  intro d hd
  let F (r s n n' : ℕ) :=
    if n.Coprime (q*d*r) ∧ n'.Coprime (q*d*s) then
      ((GevreyCutoff.cutoff ((q : ℝ) / a.Q1) : ℂ) *
        actualDispersionLambda a d r * star (actualDispersionLambda a d s) *
        a.alpha n * star (a.alpha n')) *
        E1Finite.sameCutoffS2ZeroMode a.V (q*d*r) / ((q*d*s).totient : ℂ)
    else 0
  change (∑ n ∈ a.alphaCarrier, ∑ s ∈ dyadicCarrier k,
    ∑ n' ∈ a.alphaCarrier, ∑ r ∈ dyadicCarrier k, F r s n n') = _
  calc
    _ = ∑ s ∈ dyadicCarrier k, ∑ n ∈ a.alphaCarrier, ∑ n' ∈ a.alphaCarrier,
        ∑ r ∈ dyadicCarrier k, F r s n n' := sum_comm
    _ = ∑ s ∈ dyadicCarrier k, ∑ r ∈ dyadicCarrier k, ∑ n ∈ a.alphaCarrier,
        ∑ n' ∈ a.alphaCarrier, F r s n n' := by
      apply sum_congr rfl
      intro s _
      symm
      rw [sum_comm (s := dyadicCarrier k) (t := a.alphaCarrier)]
      apply sum_congr rfl
      intro n _
      exact sum_comm
    _ = ∑ r ∈ dyadicCarrier k, ∑ s ∈ dyadicCarrier k, ∑ n ∈ a.alphaCarrier,
        ∑ n' ∈ a.alphaCarrier, F r s n n' := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro r hr
      apply sum_congr rfl
      intro s _
      exact cross_zero_pair a q d r s
        (Nat.mul_pos
          (Nat.mul_pos (smoothMajorantCarrier_pos hQ (mem_filter.mp hq).1) (dyadicCarrier_pos hd))
          (dyadicCarrier_pos hr))

private theorem cross_gram_pair (a : MediumAtom) (q d r s : ℕ) (w : ℝ) :
    (w : ℂ) * actualDispersionLambda a d r * star (actualDispersionLambda a d s) *
        (gramCenter (q*d) r s : ℂ) *
        mass a.alphaCarrier a.alpha (q*d) r * star (mass a.alphaCarrier a.alpha (q*d) s) =
      (w : ℂ) * meanPairCoefficient a (actualDispersionLambda a) q d r s *
        (density (q*d*r*s) : ℂ) := by
  simp only [meanPairCoefficient, gramCenter, density, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_natCast, Nat.cast_mul, star_div₀, star_mul, star_natCast]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- Payment of the actual zero-frequency mismatch in `ana:cross`.
The bound uses the same Gevrey cutoff mass, primitive moduli, alpha
interval, ordered rough pair and divisor weight as the common mean. -/
theorem actualCrossZero_sub_main_norm_le
    {B : ℕ} {sigma kappa c0 : ℝ} {a : MediumAtom}
    (hsigma : 0 ≤ sigma) (hAdm : MediumAdmissible B sigma kappa c0 a) (j k : ℕ) :
    let z := a.scale ^ (1 / (Real.log (Real.log a.scale)) ^ 3)
    let M := a.V * ∫ t : ℝ, GevreyCutoff.cutoff t
    ‖(∑ d ∈ dyadicCarrier j, E1Finite.physicalSameCutoffS2ZeroFixedD
        (smoothMajorantCarrier a.Q1) (dyadicCarrier k) a.alphaCarrier d a.residue a.V
        (fun q => GevreyCutoff.cutoff ((q : ℝ) / a.Q1)) (actualDispersionLambda a d) a.alpha) -
      (M : ℂ) * mainBlock a.alphaCarrier (primitiveSmoothMajorantCarrier a)
        (dyadicCarrier j) (dyadicCarrier k) a.alpha (actualDispersionLambda a)
        (fun q => GevreyCutoff.cutoff ((q : ℝ) / a.Q1))‖ ≤
      (|M| / z) * ((320 * (3 + Real.log 8)^52) * a.U^2 * (Real.log a.scale)^52 /
        (a.Q1 * (2 : ℝ)^j)) := by
  intro z M
  let Q := primitiveSmoothMajorantCarrier a
  let D := dyadicCarrier j
  let R := dyadicCarrier k
  let psi (q : ℕ) := GevreyCutoff.cutoff ((q : ℝ) / a.Q1)
  let c := meanPairCoefficient a (actualDispersionLambda a)
  let loss (q d r s : ℕ) := density (q*d*r) - density (q*d*r*s)
  let tau (q d r s : ℕ) : ℝ := (q*d*r*s).divisors.card
  have hQ : 1 ≤ a.Q1 := hAdm.2.2.1
  have hscale : 0 < a.scale := by
    exact (Real.exp_pos _).trans hAdm.2.2.2.2.2.1
  have hz : 0 < z := Real.rpow_pos_of_pos hscale _
  have hpsi (t : ℝ) : |GevreyCutoff.cutoff t| ≤ 1 := by
    have h := GevreyCutoff.cutoff_mem_Icc t
    rw [abs_of_nonneg h.1]
    exact h.2
  have hdiff :
      (∑ d ∈ D, E1Finite.physicalSameCutoffS2ZeroFixedD
        (smoothMajorantCarrier a.Q1) R a.alphaCarrier d a.residue a.V psi
        (actualDispersionLambda a d) a.alpha) -
        (M : ℂ) * mainBlock a.alphaCarrier Q D R a.alpha (actualDispersionLambda a) psi =
      ∑ q ∈ Q, ∑ d ∈ D, ∑ r ∈ R, ∑ s ∈ R,
        (M : ℂ) * (psi q : ℂ) * (c q d r s * (loss q d r s : ℂ)) := by
    rw [actualCrossZero_eq_density a j k hQ]
    unfold mainBlock
    simp only [Q, D, R, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro q _
    apply sum_congr rfl
    intro d _
    apply sum_congr rfl
    intro r _
    apply sum_congr rfl
    intro s _
    rw [cross_gram_pair a q d r s (psi q)]
    change (psi q : ℂ) * c q d r s * ((M * density (q*d*r) : ℝ) : ℂ) -
      (M : ℂ) * ((psi q : ℂ) * c q d r s * (density (q*d*r*s) : ℂ)) = _
    simp only [loss, Complex.ofReal_sub, Complex.ofReal_mul]
    ring
  change ‖(∑ d ∈ D, E1Finite.physicalSameCutoffS2ZeroFixedD
      (smoothMajorantCarrier a.Q1) R a.alphaCarrier d a.residue a.V psi
      (actualDispersionLambda a d) a.alpha) -
      (M : ℂ) * mainBlock a.alphaCarrier Q D R a.alpha (actualDispersionLambda a) psi‖ ≤ _
  rw [hdiff]
  calc
    _ ≤ ∑ q ∈ Q, ∑ d ∈ D, ∑ r ∈ R, ∑ s ∈ R, (|M| / z) *
        (|psi q| * ‖c q d r s‖ * tau q d r s) := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun q hq => ?_)
      refine (norm_sum_le _ _).trans (sum_le_sum fun d hd => ?_)
      refine (norm_sum_le _ _).trans (sum_le_sum fun r hr => ?_)
      refine (norm_sum_le _ _).trans (sum_le_sum fun s hs => ?_)
      have hp := actual_cross_zero_pair_norm_le a q d r s
        (smoothMajorantCarrier_pos hQ (mem_filter.mp hq).1) (dyadicCarrier_pos hd)
        (dyadicCarrier_pos hr) (dyadicCarrier_pos hs) hscale
      change ‖c q d r s * (loss q d r s : ℂ)‖ ≤ ‖c q d r s‖ * (tau q d r s / z) at hp
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left hp (by positivity)).trans_eq (by ring)
    _ = (|M| / z) * (∑ q ∈ Q, ∑ d ∈ D, ∑ r ∈ R, ∑ s ∈ R,
        |psi q| * ‖c q d r s‖ * tau q d r s) := by simp only [← mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (actualMeanWeightedDivisorSum_log_le a j k GevreyCutoff.cutoff hsigma hAdm hpsi)
      (div_nonneg (abs_nonneg _) hz.le)

end
end ImbalancedChen.Part3.M001
