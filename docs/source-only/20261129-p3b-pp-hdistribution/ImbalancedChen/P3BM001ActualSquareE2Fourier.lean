import ImbalancedChen.P3BM001ActualSquareE2Factors
import ImbalancedChen.Part3CommonIntervalFourier

/-! F041: exact common-period Fourier separation of the first product
upper cutoff on the actual signed-spacing prefix. The period is larger than
all s1 representatives. This is exact finite Fourier quadrature, not a
change of the underlying arithmetic cutoff or a spectral hypothesis. -/
namespace ImbalancedChen.Part3.M001
noncomputable section
open Classical Finset
open scoped BigOperators
open CommonIntervalFourier (intervalCoeff)
open IntervalHarmonicPairBoundSourceOnly
  (sum_nonzero_zmod_reindex half_reciprocal_min_sum_le_log)
open private intervalMask intervalCoeff_norm intervalDFT_eq_sum intervalCoeff_nonzero
  intervalMask_inversion from ImbalancedChen.Part3CommonIntervalFourier
open private f041Z f041SmoothPairs f041RoughPairs f041Gamma2 f041Gamma3
  f041Gamma2_norm_le_one f041Gamma3_norm_le_one f041UpperWeight f041UpperPrefix
  f041Core from ImbalancedChen.P3BM001ActualSquareE2Factors
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry (stdAddChar_norm)

/-- A common period, independent of both rough factors, the outer
arithmetic variables, the prefix and the Fourier frequency. -/
def f041FourierPeriod (a : MediumAtom) : ℕ := ⌊2*a.Q2⌋₊+2

instance (a : MediumAtom) : NeZero (f041FourierPeriod a) :=
  ⟨by unfold f041FourierPeriod; omega⟩

/-- One common pointwise envelope, rather than a separate L1 bound for
each moving row endpoint. -/
def f041FourierEnvelope (N : ℕ) (t : ZMod N) : ℝ :=
  if t = 0 then 1 else 1 / (2 * ((min t.val (N-t.val) : ℕ) : ℝ))

private theorem f041FourierEnvelope_pos (N : ℕ) [NeZero N] (t : ZMod N) :
    0 < f041FourierEnvelope N t := by
  unfold f041FourierEnvelope
  split_ifs with ht
  · norm_num
  · have h0 : t.val ≠ 0 := fun h => ht ((ZMod.val_eq_zero t).mp h)
    have hN := ZMod.val_lt t
    have hm : 0 < min t.val (N-t.val) := by omega
    positivity

private theorem f041_intervalCoeff_le_envelope {N hi : ℕ} [NeZero N]
    (hN : 2 ≤ N) (hhi : hi ≤ N) (t : ZMod N) :
    ‖intervalCoeff hi N t‖ ≤ f041FourierEnvelope N t := by
  by_cases ht : t = 0
  · subst t
    have hz : ZMod.dft (intervalMask hi N) 0 = (hi : ℂ) := by
      rw [intervalDFT_eq_sum hhi]
      simp
    rw [intervalCoeff_norm, hz, Complex.norm_natCast]
    simp [f041FourierEnvelope]
    exact (div_le_one (by exact_mod_cast (by omega : 0 < N))).mpr
      (by exact_mod_cast hhi)
  · simpa only [f041FourierEnvelope, if_neg ht] using
      intervalCoeff_nonzero hN hhi t ht

theorem f041FourierEnvelope_sum_le (N : ℕ) [NeZero N] :
    (∑ t : ZMod N, f041FourierEnvelope N t) ≤ 2 + Real.log N := by
  have heq : (∑ t ∈ (univ : Finset (ZMod N)).erase 0, f041FourierEnvelope N t) =
      ∑ j ∈ Icc 1 (N-1), (1:ℝ)/(2*((min j (N-j):ℕ):ℝ)) := by
    calc
      _ = ∑ t ∈ (univ : Finset (ZMod N)).erase 0,
          (1:ℝ)/(2*((min t.val (N-t.val):ℕ):ℝ)) := by
        apply sum_congr rfl
        intro t ht
        simp [f041FourierEnvelope, (mem_erase.mp ht).1]
      _ = _ := sum_nonzero_zmod_reindex N (fun j => (1:ℝ)/(2*((min j (N-j):ℕ):ℝ)))
  calc
    _ = (∑ t ∈ (univ : Finset (ZMod N)).erase 0, f041FourierEnvelope N t) +
        f041FourierEnvelope N 0 :=
      (sum_erase_add univ (f041FourierEnvelope N) (mem_univ (0:ZMod N))).symm
    _ ≤ _ := by
      have hzero : f041FourierEnvelope N 0 = 1 := by simp [f041FourierEnvelope]
      rw [heq, hzero]
      linarith [half_reciprocal_min_sum_le_log N]

/-- The normalized moving endpoint Fourier coefficient is unit bounded.
Clipping to N does not change any represented positive s1. -/
def f041FourierRowCoeff (N b r : ℕ) [NeZero N] (t : ZMod N) : ℂ :=
  intervalCoeff (min (b/r+1) N) N t / (f041FourierEnvelope N t : ℂ)

theorem f041FourierRowCoeff_norm_le {N : ℕ} [NeZero N]
    (hN : 2 ≤ N) (b r : ℕ) (t : ZMod N) :
    ‖f041FourierRowCoeff N b r t‖ ≤ 1 := by
  rw [f041FourierRowCoeff, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (f041FourierEnvelope_pos N t)]
  exact (div_le_one (f041FourierEnvelope_pos N t)).mpr
    (f041_intervalCoeff_le_envelope hN (min_le_right _ _) t)

private theorem f041_product_cutoff_fourier {N : ℕ} [NeZero N]
    {s r b : ℕ} (hs : s < N) (hr : 0 < r) :
    (if s*r ≤ b then (1:ℂ) else 0) =
      ∑ t : ZMod N, (f041FourierEnvelope N t : ℂ) *
        (f041FourierRowCoeff N b r t * ZMod.stdAddChar (t * (s:ZMod N))) := by
  have hcond : s < min (b/r+1) N ↔ s*r ≤ b := by
    rw [lt_min_iff]
    have hh : s < b/r+1 ↔ s*r ≤ b := by
      rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le hr]
    exact ⟨fun h => hh.mp h.1, fun h => ⟨hh.mpr h,hs⟩⟩
  have h := intervalMask_inversion (hi := min (b/r+1) N) hs
  simp only [hcond] at h
  rw [h]
  apply sum_congr rfl
  intro t _
  have hn : (f041FourierEnvelope N t : ℂ) ≠ 0 := by
    exact_mod_cast (f041FourierEnvelope_pos N t).ne'
  unfold f041FourierRowCoeff
  field_simp

/-- This phase weight contains only one-variable physical coefficient
masks, the fixed-d gate, and the common Fourier row/column coefficients.
The first product cutoff has been removed exactly. -/
def f041FourierWeight (a : MediumAtom) (d b : ℕ)
    (p z : ℕ × ℕ) (t : ZMod (f041FourierPeriod a)) : ℂ :=
  if p.1*p.2 = d then
    (f041Gamma2 a p.1 z.1 * ZMod.stdAddChar (t * (z.1 : ZMod (f041FourierPeriod a)))) *
      (f041Gamma3 a p.2 z.2 * f041FourierRowCoeff (f041FourierPeriod a) b z.2 t)
  else 0

theorem f041FourierWeight_norm_le_one
    {B : ℕ} {sigma kappa c0 : ℝ} {a : MediumAtom}
    (ha : MediumAdmissible B sigma kappa c0 a)
    (d b : ℕ) (p z : ℕ × ℕ) (t : ZMod (f041FourierPeriod a)) :
    ‖f041FourierWeight a d b p z t‖ ≤ 1 := by
  unfold f041FourierWeight
  split_ifs
  · simp only [norm_mul, stdAddChar_norm, mul_one]
    have hN : 2 ≤ f041FourierPeriod a := by unfold f041FourierPeriod; omega
    have h₁ := f041Gamma2_norm_le_one ha p.1 z.1
    have h₂ := f041Gamma3_norm_le_one ha p.2 z.2
    have h₃ := f041FourierRowCoeff_norm_le hN b z.2 t
    calc
      _ ≤ 1 * (1 * 1) := mul_le_mul h₁
        (mul_le_mul h₂ h₃ (norm_nonneg _) zero_le_one) (by positivity) zero_le_one
      _ = _ := by norm_num
  · simp

private theorem f041UpperWeight_eq_Fourier (a : MediumAtom) (d b : ℕ)
    (p z : ℕ × ℕ) (hz : z ∈ f041RoughPairs a) :
    f041UpperWeight a d b p z =
      ∑ t : ZMod (f041FourierPeriod a), (f041FourierEnvelope _ t : ℂ) *
        f041FourierWeight a d b p z t := by
  obtain ⟨hs,hr⟩ := mem_product.mp hz
  have hsN : z.1 < f041FourierPeriod a := by
    have h := (mem_Icc.mp (mem_filter.mp hs).1).2
    unfold f041FourierPeriod
    omega
  have hr0 : 0 < z.2 := (mem_Icc.mp (mem_filter.mp hr).1).1
  by_cases hp : p.1*p.2 = d
  · simp only [f041UpperWeight, f041FourierWeight, hp, true_and, if_true]
    have h := f041_product_cutoff_fourier (N := f041FourierPeriod a)
      (b := b) hsN hr0
    rw [show (if z.1*z.2 ≤ b then f041Gamma2 a p.1 z.1 *
        f041Gamma3 a p.2 z.2 else 0) =
        (if z.1*z.2 ≤ b then (1:ℂ) else 0) *
          (f041Gamma2 a p.1 z.1 * f041Gamma3 a p.2 z.2) by split_ifs <;> simp]
    rw [h,sum_mul]
    apply sum_congr rfl
    intro t _
    ring
  · simp [f041UpperWeight, f041FourierWeight, hp]

/-- Actual fixed-frequency signed-spacing sum. The other upper cutoff,
both independent d decompositions, all prefix endpoints, and the original
clean arithmetic core remain unchanged. -/
def f041FourierPrefix (a : MediumAtom) (d k sep : ℕ) (H : ℝ)
    (i : Fin 3) (y : E2GridIndex → ℕ) (b₁ b₂ : ℕ)
    (t : ZMod (f041FourierPeriod a)) : ℂ :=
  let lo := actualSquareE3CellLo a k i
  let q : E2GridIndex := .inl 0
  let w₁ : E2GridIndex := .inl 1
  let w₂ : E2GridIndex := .inl 2
  let y₀ := Function.update y q (lo q)
  ∑ v ∈ RectangularAbel.rectangle lo
      (Function.update (Function.update y₀ w₁ (lo w₁)) w₂ (lo w₂)),
    ∑ p₂ ∈ f041SmoothPairs a, ∑ z₂ ∈ f041RoughPairs a,
      ∑ p₁ ∈ f041SmoothPairs a, ∑ z₁ ∈ f041RoughPairs a,
        f041FourierWeight a d b₁ p₁ z₁ t * star (f041UpperWeight a d b₂ p₂ z₂) *
          f041Core a d k sep H i y
            (Function.update (Function.update v w₂ (z₂.1*z₂.2)) w₁ (z₁.1*z₁.2))

/-- Exact common Fourier expansion of the actual upper-cutoff prefix. -/
theorem actualSquareE3_upperPrefix_eq_Fourier
    (a : MediumAtom) (d k sep : ℕ) (H : ℝ)
    (i : Fin 3) (y : E2GridIndex → ℕ) (b₁ b₂ : ℕ) :
    f041UpperPrefix a d k sep H i y b₁ b₂ =
      ∑ t : ZMod (f041FourierPeriod a), (f041FourierEnvelope _ t : ℂ) *
        f041FourierPrefix a d k sep H i y b₁ b₂ t := by
  unfold f041UpperPrefix f041FourierPrefix
  dsimp only
  simp only [mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro v _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro p₂ _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro z₂ _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro p₁ _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro z₁ hz₁
  rw [f041UpperWeight_eq_Fourier a d b₁ p₁ z₁ hz₁, sum_mul, sum_mul]
  apply sum_congr rfl
  intro t _
  ring

/-- The common envelope pays the logarithmic cost once, for the entire
actual prefix, rather than separately for each r1 or arithmetic tuple. -/
theorem actualSquareE3_upperPrefix_norm_le_FourierMax
    (a : MediumAtom) (d k sep : ℕ) (H : ℝ)
    (i : Fin 3) (y : E2GridIndex → ℕ) (b₁ b₂ : ℕ) :
    ‖f041UpperPrefix a d k sep H i y b₁ b₂‖ ≤
      (2+Real.log (f041FourierPeriod a)) *
        (((univ : Finset (ZMod (f041FourierPeriod a))).sup
          (fun t => ‖f041FourierPrefix a d k sep H i y b₁ b₂ t‖₊) : NNReal) : ℝ) := by
  let N := f041FourierPeriod a
  let M : ℝ := (((univ : Finset (ZMod N)).sup
          (fun t => ‖f041FourierPrefix a d k sep H i y b₁ b₂ t‖₊) : NNReal) : ℝ)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  rw [actualSquareE3_upperPrefix_eq_Fourier]
  calc
    _ ≤ ∑ t : ZMod N, ‖(f041FourierEnvelope N t : ℂ) *
        f041FourierPrefix a d k sep H i y b₁ b₂ t‖ := norm_sum_le _ _
    _ ≤ ∑ t : ZMod N, f041FourierEnvelope N t * M := by
      apply sum_le_sum
      intro t _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (f041FourierEnvelope_pos N t)]
      apply mul_le_mul_of_nonneg_left _ (f041FourierEnvelope_pos N t).le
      exact NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun t : ZMod N =>
        ‖f041FourierPrefix a d k sep H i y b₁ b₂ t‖₊) (mem_univ t))
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (f041FourierEnvelope_sum_le N) hM

/-- Under the original F038 range gates the common cyclic period costs
at most six logarithms of the actual convolution scale. -/
theorem f041FourierPeriod_log_bound
    {B : ℕ} {sigma kappa c0 : ℝ} {a : MediumAtom}
    (hσ : 0 < sigma) (ha : MediumAdmissible B sigma kappa c0 a) :
    2 + Real.log (f041FourierPeriod a) ≤ 6 * Real.log a.scale := by
  rcases ha with ⟨hU, _, _, hQ2, hQ3, hx, _, _, _, hbound, _⟩
  have hX : 1 < a.scale :=
    (Real.one_lt_exp_iff.mpr (Real.exp_pos 1)).trans hx
  have hU2 : 1 ≤ a.U^2 := by nlinarith [sq_nonneg (a.U-1)]
  have hQ32 : 1 ≤ a.Q3^2 := by nlinarith [sq_nonneg (a.Q3-1)]
  have hprod : a.Q2 ≤ a.U^2*a.Q2*a.Q3^2 := by
    calc
      a.Q2 ≤ a.U^2*a.Q2 := by
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right hU2 (show 0 ≤ a.Q2 by linarith)
      _ ≤ _ := by
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left hQ32 (show 0 ≤ a.U^2*a.Q2 by positivity)
  have hpow : a.scale^(1-8*sigma) ≤ a.scale :=
    (Real.rpow_le_rpow_of_exponent_le hX.le (by linarith)).trans_eq
      (Real.rpow_one _)
  have hq : a.Q2 ≤ a.scale := hprod.trans (hbound.le.trans hpow)
  have hN : (f041FourierPeriod a : ℝ) ≤ 4*a.scale := by
    unfold f041FourierPeriod
    push_cast
    linarith [Nat.floor_le (show 0 ≤ 2*a.Q2 by positivity)]
  have hNpos : 0 < (f041FourierPeriod a : ℝ) := by
    exact_mod_cast (show 0 < f041FourierPeriod a by unfold f041FourierPeriod; omega)
  have hlogN := Real.log_le_log hNpos hN
  rw [Real.log_mul (by norm_num : (4:ℝ) ≠ 0) (by linarith : a.scale ≠ 0)] at hlogN
  have hlogX := Real.log_le_log (Real.exp_pos (Real.exp 1)) hx.le
  rw [Real.log_exp] at hlogX
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp_iff.mpr (by norm_num)
  have h4 := Real.log_le_sub_one_of_pos (by norm_num : 0 < (4:ℝ))
  linarith

/-- The original geometric admissibility, not a new scale hypothesis,
pays the entire first product Fourier separation. -/
theorem actualSquareE3_upperPrefix_norm_le_log_FourierMax
    {B : ℕ} {sigma kappa c0 : ℝ} {a : MediumAtom}
    (hσ : 0 < sigma) (ha : MediumAdmissible B sigma kappa c0 a)
    (d k sep : ℕ) (H : ℝ)
    (i : Fin 3) (y : E2GridIndex → ℕ) (b₁ b₂ : ℕ) :
    ‖f041UpperPrefix a d k sep H i y b₁ b₂‖ ≤
      (6*Real.log a.scale) *
        (((univ : Finset (ZMod (f041FourierPeriod a))).sup
          (fun t => ‖f041FourierPrefix a d k sep H i y b₁ b₂ t‖₊) : NNReal) : ℝ) := by
  refine (actualSquareE3_upperPrefix_norm_le_FourierMax a d k sep H i y b₁ b₂).trans ?_
  exact mul_le_mul_of_nonneg_right (f041FourierPeriod_log_bound hσ ha) (by positivity)

end
end ImbalancedChen.Part3.M001

