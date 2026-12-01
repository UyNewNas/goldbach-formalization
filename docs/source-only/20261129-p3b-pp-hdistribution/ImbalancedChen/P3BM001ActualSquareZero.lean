import ImbalancedChen.P3BM001ActualSquareCRT

/-!
# The clean physical S3 zero frequency and its Gram kernel

This identifies the exact zero frequency with the original clean Gram block
on the primitive, smooth q carrier and both half-open dyadic carriers.
-/

namespace ImbalancedChen.Part3.M001

noncomputable section
open Classical Finset MeasureTheory
open scoped BigOperators FourierTransform SchwartzMap

/-- The zero frequency at the same Gevrey cutoff uses its real integral. -/
theorem squareCRTZeroMode_eq_integral (V : ℝ) (L : ℕ) :
    squareCRTZeroMode V L = (((V * ∫ t : ℝ, GevreyCutoff.cutoff t) / (L : ℝ) : ℝ) : ℂ) := by
  have heval (t : ℝ) : GevreyCutoff.cutoffSchwartz t = (GevreyCutoff.cutoff t : ℂ) := rfl
  have hfourier : (𝓕 GevreyCutoff.cutoffSchwartz) 0 =
      (((∫ t : ℝ, GevreyCutoff.cutoff t) : ℝ) : ℂ) := by
    rw [SchwartzMap.fourier_coe, Real.fourier_real_eq]
    simp [heval, integral_complex_ofReal]
  rw [squareCRTZeroMode, hfourier]
  simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast]
  ring

private theorem square_actual_rough_of_nonzero (a : MediumAtom) (d s : ℕ)
    (hs : actualDispersionLambda a d s ≠ 0) :
    ∀ p : ℕ, p.Prime → p ∣ s →
      Nat.ceil (a.scale ^ (1 / (Real.log (Real.log a.scale))^3)) ≤ p := by
  let z := a.scale ^ (1 / (Real.log (Real.log a.scale))^3)
  let y := a.scale ^ (1 / Real.log (Real.log a.scale))
  obtain ⟨_, _, ⟨u, v⟩, huv, _, _, hu, hv, _, _⟩ :=
    literalLambda_nonzero_factors a (actualSmoothSupport z y a.Q2) (actualSmoothSupport z y a.Q3)
      (actualRoughSupport z a.Q2) (actualRoughSupport z a.Q3) d s hs
  have hprod : u * v = s := (Nat.mem_divisorsAntidiagonal.mp huv).1
  intro p hp hd
  rw [← hprod] at hd
  exact Nat.ceil_le.mpr ((hp.dvd_mul.mp hd).elim
    (fun h => ((actualRoughSupport_isRough z a.Q2 hu).2 p hp h).le)
    (fun h => ((actualRoughSupport_isRough z a.Q3 hv).2 p hp h).le))

/-- The exact zero coefficient of the clean physical sum is the old
clean Gram kernel evaluated on the actual S3 carriers and coefficients. -/
theorem actualDyadicSquareZero_eq_cleanGram
    (a : MediumAtom) (j k : ℕ) (T : ℝ)
    {B : ℕ} {sigma kappa c0 : ℝ} (hAdm : MediumAdmissible B sigma kappa c0 a) :
    actualDyadicSquareCRTRows a j k GevreyCutoff.cutoff T
        (fun L _ => squareCRTZeroMode a.V L) =
      ((a.V * ∫ t : ℝ, GevreyCutoff.cutoff t : ℝ) : ℂ) *
        block a.alphaCarrier (primitiveSmoothMajorantCarrier a) (dyadicCarrier j) (dyadicCarrier k)
          a.alpha (actualDispersionLambda a) (fun q => GevreyCutoff.cutoff ((q : ℝ) / a.Q1))
          (cleanMask (Nat.ceil (a.scale ^ (1 / (Real.log (Real.log a.scale))^3))) T) := by
  let L := Nat.ceil (a.scale ^ (1 / (Real.log (Real.log a.scale))^3))
  have hQ : ∀ q ∈ primitiveSmoothMajorantCarrier a, 0 < q := fun q hq =>
    smoothMajorantCarrier_pos hAdm.2.2.1 (mem_filter.mp hq).1
  have hD : ∀ d ∈ dyadicCarrier j, 0 < d := fun _ hd => dyadicCarrier_pos hd
  have hR : ∀ r ∈ dyadicCarrier k, 0 < r := fun _ hr => dyadicCarrier_pos hr
  have ha : ∀ n ∈ a.alphaCarrier, a.alpha n ≠ 0 → ∀ p : ℕ, p.Prime → p ∣ n → L ≤ p := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, ha, _, _, _, _⟩ := hAdm
    exact fun n hn hz p hp hd => Nat.ceil_le.mpr (ha n hn hz p hp hd).le
  have heta : ∀ d ∈ dyadicCarrier j, ∀ s ∈ dyadicCarrier k,
      actualDispersionLambda a d s ≠ 0 → ∀ p : ℕ, p.Prime → p ∣ s → L ≤ p :=
    fun d _ s _ h => square_actual_rough_of_nonzero a d s h
  rw [block_clean_eq_literal a.alphaCarrier (primitiveSmoothMajorantCarrier a) (dyadicCarrier j)
    (dyadicCarrier k) a.alpha (actualDispersionLambda a)
    (fun q => GevreyCutoff.cutoff ((q : ℝ) / a.Q1)) hQ hD hR L T ha heta]
  unfold actualDyadicSquareCRTRows pairMass
  simp only [mul_sum]
  refine sum_congr rfl fun q _ => sum_congr rfl fun d _ =>
    sum_congr rfl fun r _ => sum_congr rfl fun s _ =>
    sum_congr rfl fun n₁ _ => sum_congr rfl fun n₂ _ => ?_
  have he :
      squareCRTActive T (q * d) r s n₁ n₂ ↔
        Nat.ModEq (q * d) n₁ n₂ ∧ n₁.Coprime (q * d * r) ∧ n₂.Coprime (q * d * s) ∧
          (q * d * r).Coprime s ∧ n₁.Coprime n₂ ∧ ¬nearBad T n₁ n₂ := by
    unfold squareCRTActive squareCleanMask
    tauto
  by_cases hact : squareCRTActive T (q * d) r s n₁ n₂
  · simp only [if_pos hact, if_pos (he.mp hact), squareCRTZeroMode_eq_integral,
      squareWeight, star_mul, Complex.ofReal_div, Nat.cast_mul,
      Complex.ofReal_mul, Complex.ofReal_natCast]
    ring
  · simp only [if_neg hact, if_neg (fun h => hact (he.mpr h)), mul_zero]

end
end ImbalancedChen.Part3.M001
