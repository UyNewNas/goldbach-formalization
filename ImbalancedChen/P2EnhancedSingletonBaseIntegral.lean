import ImbalancedChen.P2EnhancedSingletonNativeLower
import MathlibNt.Wu2008DoubleSieve.PrimeCoefficientSourceIntegral
import MathlibNt.Wu2008DoubleSieve.PrimeCoefficientDivisors
import MathlibNt.Wu2008DoubleSieve.ReboxingNormalization

/-!
The original logarithmic multiplier for each of the three negative
singletons. The sum uses the child singular series and child logarithm,
with the same total level as the parent.
-/

namespace ImbalancedChen.P2EnhancedSingletonBaseIntegral

noncomputable section

open Finset Set Filter Wu2008DoubleSieve
open P2EnhancedSingletonNativeLower
open scoped Classical Interval Topology

def childArg (R s0 : ℝ) (p : ℕ) : ℝ :=
  s0 * (1 - Real.log (p : ℝ) / Real.log R)

def singletonBase (s0 t : ℝ) : ℝ :=
  ∫ u in (1 / s0)..(1 / t), Real.log (s0 * (1 - u) - 1) / (u * (1 - u))

private def logProfile (s0 v : ℝ) : ℝ :=
  Real.log (max 1 (s0 * (1 - 1 / (v + 1)) - 1))

private theorem profile_continuous (s0 : ℝ) {A : Set ℝ} (hA : ∀ v ∈ A, 1 ≤ v) :
    ContinuousOn (logProfile s0) A := by
  unfold logProfile
  apply ContinuousOn.log _ (fun _ _ => (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne')
  apply continuousOn_const.sup
  apply ContinuousOn.sub _ continuousOn_const
  apply ContinuousOn.mul continuousOn_const
  apply ContinuousOn.sub continuousOn_const
  exact continuousOn_const.div (continuousOn_id.add continuousOn_const) (fun v h => by
    change v + 1 ≠ 0
    linarith [hA v h])

private theorem profile_mono {s0 : ℝ} (hs0 : 0 ≤ s0) :
    MonotoneOn (logProfile s0) (Icc 1 10) := by
  intro u hu v _ huv
  have hpos : 0 < u + 1 := by linarith [hu.1]
  unfold logProfile
  apply Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  exact max_le_max le_rfl (sub_le_sub_right
    (mul_le_mul_of_nonneg_left (sub_le_sub_left
      (one_div_le_one_div_of_le hpos (by linarith)) _) hs0) _)

private theorem profile_abs_le {s0 v loss : ℝ} (hs0 : 0 ≤ s0) (hs05 : s0 ≤ 5)
    (hv : 1 ≤ v) (hloss : 0 ≤ loss) (hloss1 : loss ≤ 1) :
    |logProfile s0 v - loss| ≤ 3 := by
  have hv1 : 0 < v + 1 := by linarith
  have hA : s0 * (1 - 1 / (v + 1)) - 1 ≤ 4 := by
    have hh := mul_le_mul_of_nonneg_left (sub_le_self 1 (by positivity : 0 ≤ 1 / (v + 1))) hs0
    linarith
  have hL := Real.log_le_sub_one_of_pos
    (lt_of_lt_of_le zero_lt_one (le_max_left 1 (s0 * (1 - 1 / (v + 1)) - 1)))
  have hU := max_le (by norm_num : (1 : ℝ) ≤ 4) hA
  have hNon := Real.log_nonneg (le_max_left 1 (s0 * (1 - 1 / (v + 1)) - 1))
  unfold logProfile
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem child_arg_bounds {R s0 t : ℝ} {p : ℕ} (hR : 1 < R)
    (ht : 2 ≤ t) (ht0 : t ≤ s0) (hs05 : s0 ≤ 5)
    (hgate : 2 ≤ s0 * (1 - 1 / t))
    (hp : p ∈ primeWindow 1 (R ^ (1 / s0)) (R ^ (1 / t))) :
    2 ≤ childArg R s0 p ∧ childArg R s0 p ≤ 4 := by
  have hs0 : 0 < s0 := by linarith
  have hposR : 0 < R := by linarith
  have hlog := Real.log_pos hR
  obtain ⟨hp', _, hlow, hhi⟩ := mem_primeWindow.mp hp
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp'.pos
  have h1 := Real.log_le_log (Real.rpow_pos_of_pos hposR _) hlow
  have h2 := Real.log_lt_log hp0 hhi
  rw [Real.log_rpow hposR] at h1 h2
  have hl := (le_div_iff₀ hlog).mpr h1
  have hh := (div_lt_iff₀ hlog).mpr h2
  have hmul := mul_le_mul_of_nonneg_left hl hs0.le
  have hmul' := mul_le_mul_of_nonneg_left hh.le hs0.le
  rw [mul_div_cancel₀ _ hs0.ne'] at hmul
  unfold childArg
  constructor <;> linarith

private theorem profile_log_coordinate {R s0 t : ℝ} {p : ℕ}
    (hR : 1 < R) (ht : 2 ≤ t) (ht0 : t ≤ s0) (hs05 : s0 ≤ 5)
    (hgate : 2 ≤ s0 * (1 - 1 / t))
    (hp : p ∈ primeWindow 1 (R ^ (1 / s0)) (R ^ (1 / t))) :
    logProfile s0 (Real.log R / Real.log (p : ℝ) - 1) =
      Real.log (childArg R s0 p - 1) := by
  have hp' := (mem_primeWindow.mp hp).1
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp'.one_lt)
  have hlogR := Real.log_pos hR
  have heq : 1 / (Real.log R / Real.log (p : ℝ) - 1 + 1) =
      Real.log (p : ℝ) / Real.log R := by
    rw [sub_add_cancel, one_div_div]
  have harg := (child_arg_bounds hR ht ht0 hs05 hgate hp).1
  unfold logProfile
  rw [heq, ← childArg, max_eq_right (by linarith)]

private theorem profile_change_of_variables {s0 t loss : ℝ}
    (ht : 2 ≤ t) (ht0 : t ≤ s0)
    (hgate : 2 ≤ s0 * (1 - 1 / t)) :
    (∫ v in (t - 1)..(s0 - 1), (logProfile s0 v - loss) / v) =
      ∫ u in (1 / s0)..(1 / t), (Real.log (s0 * (1 - u) - 1) - loss) / (u * (1 - u)) := by
  have hs0 : 0 < s0 := by linarith
  have htpos : 0 < t := by linarith
  have hle := one_div_le_one_div_of_le htpos ht0
  let g : ℝ → ℝ := fun u => 1 / u - 1
  let F : ℝ → ℝ := fun v => (logProfile s0 v - loss) / v
  have hu (u : ℝ) (hu : u ∈ uIcc (1 / s0) (1 / t)) : 0 < u ∧ u ≤ 1 / 2 := by
    rw [uIcc_of_le hle] at hu
    exact ⟨(one_div_pos.mpr hs0).trans_le hu.1,
      hu.2.trans (one_div_le_one_div_of_le (by norm_num) ht)⟩
  have hg (u : ℝ) (h : u ∈ uIcc (1 / s0) (1 / t)) : 1 ≤ g u := by
    dsimp [g]
    have hinv : (1 / (1 / 2 : ℝ)) = 2 := by norm_num
    have hh' := one_div_le_one_div_of_le (hu u h).1 (hu u h).2
    rw [hinv] at hh'
    linarith
  have hgder : ∀ u ∈ uIcc (1 / s0) (1 / t), HasDerivAt g (-(1 / u ^ 2)) u := by
    intro u h
    have hh := ((hasDerivAt_const u (1 : ℝ)).div (hasDerivAt_id u) (hu u h).1.ne').sub_const 1
    simpa only [g, Pi.div_apply, id, zero_mul, one_mul, zero_sub, neg_div] using hh
  have hdercont : ContinuousOn (fun u : ℝ => -(1 / u ^ 2)) (uIcc (1 / s0) (1 / t)) :=
    (continuousOn_const.div (continuousOn_id.pow 2)
      (fun u h => pow_ne_zero _ (hu u h).1.ne')).neg
  have hF : ContinuousOn F (g '' uIcc (1 / s0) (1 / t)) := by
    have hv (v : ℝ) (h : v ∈ g '' uIcc (1 / s0) (1 / t)) : 1 ≤ v := by
      obtain ⟨u, hu, rfl⟩ := h
      exact hg u hu
    exact ((profile_continuous s0 hv).sub continuousOn_const).div
      continuousOn_id (fun v h => by change v ≠ 0; linarith [hv v h])
  have hsub := intervalIntegral.integral_comp_mul_deriv' hgder hdercont hF
  have hal : g (1 / s0) = s0 - 1 := by dsimp [g]; rw [one_div_one_div]
  have hbe : g (1 / t) = t - 1 := by dsimp [g]; rw [one_div_one_div]
  rw [hal, hbe] at hsub
  change (∫ v in (t - 1)..(s0 - 1), F v) = _
  rw [intervalIntegral.integral_symm (s0 - 1) (t - 1), ← hsub, ← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro u h
  have hu0 := (hu u h).1.ne'
  have hu1 : 1 - u ≠ 0 := by linarith [(hu u h).2]
  have huc := h
  rw [uIcc_of_le hle] at huc
  have harg : 2 ≤ s0 * (1 - u) :=
    hgate.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left huc.2 _) hs0.le)
  have hprofile : logProfile s0 (g u) = Real.log (s0 * (1 - u) - 1) := by
    simp only [g, logProfile, sub_add_cancel, one_div_one_div]
    rw [max_eq_right (by linarith)]
  simp only [Function.comp_apply, F, hprofile, g]
  field_simp [hu0, hu1]

private theorem perturbation_integral_lower {s0 t loss : ℝ}
    (ht : 2 ≤ t) (ht0 : t ≤ s0) (hs05 : s0 ≤ 5) (hloss : 0 ≤ loss) :
    (∫ v in (t - 1)..(s0 - 1), logProfile s0 v / v) - 3 * loss ≤
      ∫ v in (t - 1)..(s0 - 1), (logProfile s0 v - loss) / v := by
  have hInt : IntervalIntegrable (fun v => logProfile s0 v / v) MeasureTheory.volume
      (t - 1) (s0 - 1) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by linarith : t - 1 ≤ s0 - 1)]
    exact (profile_continuous s0 (fun v hv => by linarith [hv.1])).div
      continuousOn_id (fun v hv => by change v ≠ 0; linarith [hv.1])
  have hlInt : IntervalIntegrable (fun v : ℝ => loss / v) MeasureTheory.volume
      (t - 1) (s0 - 1) := by
    apply ContinuousOn.intervalIntegrable
    exact continuousOn_const.div continuousOn_id (fun v hv => by
      rw [uIcc_of_le (by linarith : t - 1 ≤ s0 - 1)] at hv
      linarith [hv.1])
  have hL : (∫ v in (t - 1)..(s0 - 1), loss / v) ≤ 3 * loss := by
    calc
      _ ≤ ∫ _v in (t - 1)..(s0 - 1), loss :=
        intervalIntegral.integral_mono_on (by linarith) hlInt
          (continuous_const.intervalIntegrable _ _) (fun v hv =>
          div_le_self hloss (by linarith [hv.1]))
      _ = (s0 - t) * loss := by simp only [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hloss
  simp_rw [sub_div]
  rw [intervalIntegral.integral_sub hInt hlInt]
  linarith

/-- The genuine half-open prime sum has the original log multiplier.
Only an arbitrarily small uniform loss and the actual prime deletions
are paid here. The same theorem instantiates at t=s, phi2, phi3. -/
theorem singleton_prime_multiplier {eta epsilon : ℝ} (heta : 0 < eta) (heps : 0 < epsilon) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N d : ℕ, T ≤ N → 0 < d → d ≤ N →
      ∀ R s0 t loss : ℝ, 1 < R → 2 ≤ t → t ≤ s0 → s0 ≤ 5 →
      2 ≤ s0 * (1 - 1 / t) → (N : ℝ) ^ eta ≤ R ^ (1 / s0) →
      0 ≤ loss → loss ≤ 1 → loss ≤ epsilon / 6 →
      singletonBase s0 t - epsilon ≤
        ∑ p ∈ primeWindow (d * N) (R ^ (1 / s0)) (R ^ (1 / t)),
          (Real.log (childArg R s0 p - 1) - loss) /
            (((p : ℝ) - 2) * (1 - Real.log (p : ℝ) / Real.log R)) := by
  obtain ⟨R0, _, hquad⟩ := primeCoefficient_source_log_uniform
    (B := 3) (by norm_num) (show 0 < epsilon / 4 by positivity)
  obtain ⟨T1, hdelete⟩ := primeCoefficient_all_to_coprime_uniform (η := eta / 2) (B := 3)
    (half_pos heta) (by norm_num) (show 0 < epsilon / 4 by positivity)
  have hscale : Tendsto (fun N : ℕ => (N : ℝ) ^ eta) atTop atTop :=
    (tendsto_rpow_atTop heta).comp tendsto_natCast_atTop_atTop
  obtain ⟨T2, hlarge⟩ := eventually_atTop.mp
    (hscale.eventually (eventually_ge_atTop R0))
  refine ⟨max 4 (max T1 T2), le_max_left _ _, ?_⟩
  intro N d hNT hd hdN R s0 t loss hR ht ht0 hs05 hgate hcut hloss h1 he
  have hN : 4 ≤ N := by omega
  have hR0 : 0 < R := by linarith
  have hs0 : 0 < s0 := by linarith
  have htpos : 0 < t := by linarith
  have hRlo : R ^ (1 / s0) ≤ R := Real.rpow_le_self_of_one_le hR.le (by
    apply (div_le_iff₀ hs0).mpr
    linarith)
  have hRhi : R ^ (1 / t) ≤ R ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hR.le
      (one_div_le_one_div_of_le (by norm_num) ht)
  have hNM : N ≤ d * N := Nat.le_mul_of_pos_left _ hd
  have hMscale : ((d * N : ℕ) : ℝ) ^ (eta / 2) ≤ (N : ℝ) ^ eta := by
    calc
      _ ≤ ((N : ℝ) ^ (2 : ℝ)) ^ (eta / 2) := by
        rw [Nat.cast_mul, Real.rpow_two, pow_two]
        apply Real.rpow_le_rpow (by positivity) _ (by positivity)
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hdN) (Nat.cast_nonneg _)
      _ = _ := by
        rw [← Real.rpow_mul (Nat.cast_nonneg N)]
        ring_nf
  let f := fun v : ℝ => logProfile s0 v - loss
  have hf : MonotoneOn f (Icc 1 10) := fun a ha b hb hab =>
    sub_le_sub_right (profile_mono hs0.le ha hb hab) _
  have hb (v : ℝ) (hv : 1 ≤ v) : |f v| ≤ 3 :=
    profile_abs_le hs0.le hs05 hv hloss h1
  have hsum := hquad R (((hlarge N (by omega : T2 ≤ N)).trans hcut).trans hRlo)
    f hf (fun v hv => hb v hv.1) t s0 ht ht0 (by linarith)
  have hpabs (p : ℕ) (hp : p ∈ primeWindow 1 (R ^ (1 / s0)) (R ^ (1 / t))) :
      |f (Real.log R / Real.log (p : ℝ) - 1)| ≤ 3 := by
    apply hb
    have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr (mem_primeWindow.mp hp).1.pos
    have hlogp : 0 < Real.log (p : ℝ) :=
      Real.log_pos (by exact_mod_cast (mem_primeWindow.mp hp).1.one_lt)
    have hh := Real.log_le_log hp0 ((mem_primeWindow.mp hp).2.2.2.le.trans hRhi)
    rw [Real.log_rpow hR0] at hh
    have hratio : 2 ≤ Real.log R / Real.log (p : ℝ) := (le_div_iff₀ hlogp).mpr (by linarith)
    linarith
  have hD := hdelete (d * N) ((show T1 ≤ N by omega).trans hNM) R
    (R ^ (1 / s0)) (R ^ (1 / t)) (fun p => f (Real.log R / Real.log (p : ℝ) - 1))
    hR (hMscale.trans hcut) hRhi hpabs
  have hintegral : singletonBase s0 t - 3 * loss ≤
      ∫ v in (t - 1)..(s0 - 1), f v / v := by
    have h := perturbation_integral_lower ht ht0 hs05 hloss
    have hchange := profile_change_of_variables ht ht0 hgate (loss := 0)
    simp only [sub_zero] at hchange
    rw [hchange] at h
    simpa only [singletonBase, sub_zero, f] using h
  have hsum' :
      (∑ p ∈ primeWindow (d * N) (R ^ (1 / s0)) (R ^ (1 / t)), wuPrimeCoefficientWeight f R p) =
        ∑ p ∈ primeWindow (d * N) (R ^ (1 / s0)) (R ^ (1 / t)),
          (Real.log (childArg R s0 p - 1) - loss) /
            (((p : ℝ) - 2) * (1 - Real.log (p : ℝ) / Real.log R)) := by
    apply sum_congr rfl
    intro p hp
    obtain ⟨hp, _, hlo, hhi⟩ := mem_primeWindow.mp hp
    unfold wuPrimeCoefficientWeight f
    rw [profile_log_coordinate hR ht ht0 hs05 hgate
      (mem_primeWindow.mpr ⟨hp, Nat.coprime_one_right _, hlo, hhi⟩)]
  rw [← hsum']
  change |(∑ p ∈ primeWindow 1 (R ^ (1 / s0)) (R ^ (1 / t)), wuPrimeCoefficientWeight f R p) -
    (∑ p ∈ primeWindow (d * N) (R ^ (1 / s0)) (R ^ (1 / t)), wuPrimeCoefficientWeight f R p)| ≤ _ at hD
  linarith [(abs_le.mp hsum).1, (abs_le.mp hD).2]

end
end ImbalancedChen.P2EnhancedSingletonBaseIntegral
