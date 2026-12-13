import ImbalancedChen.Part3CommonIntervalFourier

/-! F041.S07 V4: generalize the existing dyadic-prefix completion to an arbitrary common integer subinterval. Candidate, not yet compiled. -/

namespace ImbalancedChen.Part3.V4CommonIntegerInterval

noncomputable section
open Classical Finset
open scoped BigOperators
open ActualIntervalGeometricSumSourceOnly (phaseAt)
open IntervalFourierChordLowerSourceOnly (normalized_interval_fourier_coeff_bound)
open IntervalHarmonicPairBoundSourceOnly (cyclic_coefficient_l1_le_two_add_log)

private def intervalMask (lo hi N : ℕ) (r : ZMod N) : ℂ :=
  if r.val ∈ Finset.Ico lo hi then 1 else 0

/-- Inverse-normalized Fourier coefficient of the integer interval `[lo,hi)`. -/
def intervalCoeff (lo hi N : ℕ) [NeZero N] (r : ZMod N) : ℂ :=
  (N : ℂ)⁻¹ * ZMod.dft (intervalMask lo hi N) r

private theorem sum_zmod_by_natVal (N : ℕ) [NeZero N] (f : ℕ → ℂ) :
    (∑ r : ZMod N, f r.val) = ∑ m ∈ Finset.range N, f m := by
  refine Finset.sum_bij' (fun r _ => r.val) (fun m _ => (m : ZMod N))
    (fun r _ => ?_) (fun _ _ => ?_) (fun r _ => ?_) (fun m hm => ?_) (fun _ _ => rfl)
  · exact Finset.mem_range.mpr (ZMod.val_lt r)
  · exact Finset.mem_univ _
  · exact ZMod.natCast_zmod_val r
  · exact ZMod.val_natCast_of_lt (Finset.mem_range.mp hm)

private theorem intervalDFT_eq_sum {lo hi N : ℕ} [NeZero N] (hhi : hi ≤ N) (r : ZMod N) :
    ZMod.dft (intervalMask lo hi N) r =
      ∑ m ∈ Finset.Ico lo hi, ZMod.stdAddChar (-((m : ZMod N) * r)) := by
  have hfilter : (Finset.range N).filter (fun m => m ∈ Finset.Ico lo hi) = Finset.Ico lo hi := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_range]
    exact and_iff_right_of_imp (fun hm => (Finset.mem_Ico.mp hm).2.trans_le hhi)
  rw [ZMod.dft_apply]
  simp only [smul_eq_mul]
  calc
    _ = ∑ x : ZMod N, if x.val ∈ Finset.Ico lo hi then
          ZMod.stdAddChar (-((x.val : ZMod N) * r)) else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : x.val ∈ Finset.Ico lo hi
      · rw [intervalMask, if_pos hx, if_pos hx, mul_one, ZMod.natCast_zmod_val]
      · rw [intervalMask, if_neg hx, if_neg hx, mul_zero]
    _ = ∑ m ∈ Finset.range N, if m ∈ Finset.Ico lo hi then
          ZMod.stdAddChar (-((m : ZMod N) * r)) else 0 :=
      sum_zmod_by_natVal N (fun m => if m ∈ Finset.Ico lo hi then
        ZMod.stdAddChar (-((m : ZMod N) * r)) else 0)
    _ = _ := by rw [← Finset.sum_filter, hfilter]

private theorem intervalCoeff_norm {lo hi N : ℕ} [NeZero N] (r : ZMod N) :
    ‖intervalCoeff lo hi N r‖ = ‖ZMod.dft (intervalMask lo hi N) r‖ / (N : ℝ) := by
  rw [intervalCoeff, norm_mul, norm_inv, Complex.norm_natCast, div_eq_mul_inv]
  ring

private theorem cyclicCharacter_eq_exp (N : ℕ) [NeZero N] (r : ZMod N) (m : ℕ) :
    ZMod.stdAddChar (r * (m : ZMod N)) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (r.val : ℂ) * (m : ℂ) / (N : ℂ)) := by
  have hc : r * (m : ZMod N) = ((r.val * m : ℕ) : ZMod N) := by
    simp only [Nat.cast_mul, ZMod.natCast_zmod_val]
  rw [hc, ZMod.stdAddChar_apply, ZMod.toCircle_natCast]
  push_cast
  congr 1
  ring

private theorem intervalCoeff_nonzero {lo hi N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (hlo : lo ≤ hi) (hhi : hi ≤ N) (r : ZMod N) (hr0 : r ≠ 0) :
    ‖intervalCoeff lo hi N r‖ ≤ (1 : ℝ) / (2 * ((min r.val (N - r.val) : ℕ) : ℝ)) := by
  let s : ℕ := N - r.val
  have hrval0 : r.val ≠ 0 := fun hz => hr0 ((ZMod.val_eq_zero r).mp hz)
  have hrvalN := ZMod.val_lt r
  have hs1 : 1 ≤ s := by dsimp [s]; omega
  have hsN : s < N := by dsimp [s]; omega
  have hsCast : (s : ZMod N) = -r := by
    dsimp [s]
    rw [Nat.cast_sub (Nat.le_of_lt hrvalN), ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub]
  have hmin : min s (N - s) = min r.val (N - r.val) := by dsimp [s]; omega
  have hphase (m : ℕ) : ZMod.stdAddChar (-((m : ZMod N) * r)) =
      phaseAt ((s : ℝ) / (N : ℝ)) m := by
    have hc : -((m : ZMod N) * r) = (s : ZMod N) * (m : ZMod N) := by rw [hsCast]; ring
    rw [hc, cyclicCharacter_eq_exp, ZMod.val_natCast_of_lt hsN]
    unfold phaseAt
    push_cast
    congr 1
    ring
  rw [intervalCoeff_norm, intervalDFT_eq_sum hhi]
  simp_rw [hphase]
  have hbound := normalized_interval_fourier_coeff_bound N s lo hi hN hs1 hsN hlo
  simpa only [hmin] using (le_min_iff.mp hbound).2

/-- The normalized DFT of the interval mask itself pays the logarithmic cost. -/
theorem intervalCoeff_l1 {lo hi N : ℕ} [NeZero N] (hN : 2 ≤ N) (hlo : lo ≤ hi) (hhi : hi ≤ N) :
    (∑ r : ZMod N, ‖intervalCoeff lo hi N r‖) ≤ 2 + Real.log N := by
  apply cyclic_coefficient_l1_le_two_add_log N hN (intervalCoeff lo hi N)
  · have hzero : ZMod.dft (intervalMask lo hi N) 0 = ((hi-lo : ℕ) : ℂ) := by
      rw [intervalDFT_eq_sum hhi]
      simp [Nat.card_Ico]
    rw [intervalCoeff_norm, hzero, Complex.norm_natCast]
    exact (div_le_one (by exact_mod_cast (by omega : 0 < N))).mpr (by exact_mod_cast (show hi-lo ≤ N by omega))
  · exact intervalCoeff_nonzero hN hlo hhi

private theorem intervalMask_inversion {lo hi N m : ℕ} [NeZero N] (hm : m < N) :
    (if lo ≤ m ∧ m < hi then (1 : ℂ) else 0) =
      ∑ r : ZMod N, intervalCoeff lo hi N r * ZMod.stdAddChar (r * (m : ZMod N)) := by
  have hinv := congrArg (fun g : ZMod N → ℂ => g (m : ZMod N))
    ((ZMod.dft (N := N) (E := ℂ)).symm_apply_apply (intervalMask lo hi N))
  rw [ZMod.invDFT_apply] at hinv
  simp only [smul_eq_mul, intervalMask, ZMod.val_natCast_of_lt hm, Finset.mem_Ico] at hinv
  rw [← hinv, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  unfold intervalCoeff
  ring

private theorem common_phase_shift (N : ℕ) [NeZero N] (r : ZMod N) (m : ℕ) (ω : ℝ) :
    ZMod.stdAddChar (r * (m : ZMod N)) * phaseAt ω m =
      phaseAt (ω + (r.val : ℝ) / N) m := by
  rw [cyclicCharacter_eq_exp, phaseAt, phaseAt, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- `v m` may be the complete vector of levels and spectral multiplicities. -/
def phaseSum {E : Type*} [AddCommMonoid E] [SMul ℂ E]
    (S : Finset ℕ) (ω : ℝ) (v : ℕ → E) : E := ∑ m ∈ S, phaseAt ω m • v m

/-- All coordinates use exactly one common interval and one shifted phase. -/
theorem v4CommonInterval_completion {E : Type*} [AddCommGroup E] [Module ℂ E]
    (S : Finset ℕ) (lo hi N : ℕ) [NeZero N] (hS : ∀ m ∈ S, m < N)
    (ω : ℝ) (v : ℕ → E) :
    phaseSum (S.filter (fun m => lo ≤ m ∧ m < hi)) ω v =
      ∑ r : ZMod N, intervalCoeff lo hi N r •
        phaseSum S (ω + (r.val : ℝ) / N) v := by
  calc
    _ = ∑ m ∈ S, (if lo ≤ m ∧ m < hi then (1 : ℂ) else 0) • (phaseAt ω m • v m) := by
      rw [phaseSum, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro m hm
      by_cases h : lo ≤ m ∧ m < hi <;> simp [h]
    _ = ∑ m ∈ S,
        (∑ r : ZMod N, intervalCoeff lo hi N r * ZMod.stdAddChar (r * (m : ZMod N))) •
          (phaseAt ω m • v m) := by
      apply Finset.sum_congr rfl
      intro m hm
      rw [intervalMask_inversion (hS m hm)]
    _ = _ := by
      simp_rw [phaseSum, Finset.sum_smul, Finset.smul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro m _
      rw [smul_smul, smul_smul, mul_assoc, common_phase_shift]

/-- Finite weighted-vector norm completion. The chosen phase is shared across
all levels, because the maximum is taken after forming the complete vector. -/
theorem v4CommonInterval_norm_sq_le_one_phase {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (S : Finset ℕ) (lo hi N : ℕ) [NeZero N] (hN : 2 ≤ N) (hlo : lo ≤ hi) (hhi : hi ≤ N) (hS : ∀ m ∈ S, m < N) (ω : ℝ) (v : ℕ → E) :
    ∃ ω' : ℝ, ‖phaseSum (S.filter (fun m => lo ≤ m ∧ m < hi)) ω v‖ ^ 2 ≤
      (2 + Real.log (N : ℝ)) ^ 2 * ‖phaseSum S ω' v‖ ^ 2 := by
  let g := fun r : ZMod N => phaseSum S (ω + (r.val : ℝ) / N) v
  obtain ⟨r, _, hr⟩ := Finset.exists_mem_eq_sup'
    (Finset.univ_nonempty : (Finset.univ : Finset (ZMod N)).Nonempty) (fun k => ‖g k‖)
  have hmax (k : ZMod N) : ‖g k‖ ≤ ‖g r‖ := by
    rw [← hr]
    exact Finset.le_sup' (fun s => ‖g s‖) (Finset.mem_univ k)
  have hnorm : ‖phaseSum (S.filter (fun m => lo ≤ m ∧ m < hi)) ω v‖ ≤ (2 + Real.log N) * ‖g r‖ := by
    calc
      _ ≤ ∑ s : ZMod N, ‖intervalCoeff lo hi N s • g s‖ := by
        rw [v4CommonInterval_completion S lo hi N hS ω v]
        exact norm_sum_le _ _
      _ ≤ ∑ s : ZMod N, ‖intervalCoeff lo hi N s‖ * ‖g r‖ := by
        apply Finset.sum_le_sum
        intro s _
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (hmax s) (norm_nonneg _)
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (intervalCoeff_l1 hN hlo hhi) (norm_nonneg _)
  refine ⟨ω + (r.val : ℝ) / N, ?_⟩
  simpa only [mul_pow, g] using pow_le_pow_left₀ (norm_nonneg _) hnorm 2

/-- Apply the common phase to the actual quadratic sum over all indices.
An index can include both a level and a multiplicity slot. -/
theorem v4CommonInterval_weighted_energy_le_one_phase {ι : Type*} [Fintype ι]
    (S : Finset ℕ) (lo hi N : ℕ) [NeZero N] (hN : 2 ≤ N) (hlo : lo ≤ hi) (hhi : hi ≤ N) (hS : ∀ m ∈ S, m < N) (ω : ℝ) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (a : ι → ℕ → ℂ) :
    ∃ ω' : ℝ,
      (∑ i, w i * ‖∑ m ∈ S.filter (fun m => lo ≤ m ∧ m < hi), phaseAt ω m * a i m‖ ^ 2) ≤
        (2 + Real.log (N : ℝ)) ^ 2 *
          (∑ i, w i * ‖∑ m ∈ S, phaseAt ω' m * a i m‖ ^ 2) := by
  let v : ℕ → EuclideanSpace ℂ ι := fun m =>
    WithLp.toLp 2 (fun i => (Real.sqrt (w i) : ℂ) * a i m)
  have hcoord (S : Finset ℕ) (ρ : ℝ) (i : ι) :
      phaseSum S ρ v i = (Real.sqrt (w i) : ℂ) * (∑ m ∈ S, phaseAt ρ m * a i m) := by
    let ev : EuclideanSpace ℂ ι →ₗ[ℂ] ℂ := PiLp.projₗ 2 (fun _ : ι => ℂ) i
    change ev (phaseSum S ρ v) = _
    rw [phaseSum, map_sum, Finset.mul_sum]
    simp only [map_smul, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro m _
    change phaseAt ρ m * ((Real.sqrt (w i) : ℂ) * a i m) = _
    ring
  have henergy (S : Finset ℕ) (ρ : ℝ) :
      ‖phaseSum S ρ v‖ ^ 2 = ∑ i, w i * ‖∑ m ∈ S, phaseAt ρ m * a i m‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    apply Finset.sum_congr rfl
    intro i _
    rw [hcoord, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hw i)]
  obtain ⟨ω', hω'⟩ := v4CommonInterval_norm_sq_le_one_phase S lo hi N hN hlo hhi hS ω v
  exact ⟨ω', by simpa only [henergy] using hω'⟩

/-- A uniform full-block bound therefore also bounds its clipped energy,
with the genuine finite completion cost. -/
theorem v4CommonInterval_weighted_energy_le_uniform_bound {ι : Type*} [Fintype ι]
    (S : Finset ℕ) (lo hi N : ℕ) [NeZero N] (hN : 2 ≤ N) (hlo : lo ≤ hi) (hhi : hi ≤ N) (hS : ∀ m ∈ S, m < N) (ω bound : ℝ) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (a : ι → ℕ → ℂ)
    (full_uniform : ∀ ρ : ℝ, (∑ i, w i * ‖∑ m ∈ S, phaseAt ρ m * a i m‖ ^ 2) ≤ bound) :
    (∑ i, w i * ‖∑ m ∈ S.filter (fun m => lo ≤ m ∧ m < hi), phaseAt ω m * a i m‖ ^ 2) ≤
      (2 + Real.log (N : ℝ)) ^ 2 * bound := by
  obtain ⟨ω', hω'⟩ := v4CommonInterval_weighted_energy_le_one_phase S lo hi N hN hlo hhi hS ω w hw a
  exact hω'.trans (mul_le_mul_of_nonneg_left (full_uniform ω') (sq_nonneg _))

end
end ImbalancedChen.Part3.V4CommonIntegerInterval
