import ImbalancedChen.P3BActualFarLowBetaLargeMode

namespace ImbalancedChen.P3BActualTaggedSmoothRemainder
noncomputable section
open Classical Finset Part3 Part3.M001
open scoped BigOperators
open private discrepancy_eq_nonprincipal_characters from ImbalancedChen.P3BActualTaggedConductorSplit
open private finiteCarrier tau from ImbalancedChen.P3BM001FiniteZeroFrequency

/-- The auxiliary level is fixed while the centered modulus varies.
Both original coprimality masks are retained by the atom. -/
private def cofactorLowAtom (d : MediumAtom) (N k : ℕ) (T : ℝ) : MediumAtom :=
  { d with
    residue := (N:ℤ)
    alpha := fun n => if n.Coprime k then d.alpha n else 0
    beta := fun m => if m.Coprime k then lowBeta d T m / (T:ℂ) else 0 }

private theorem masked_amplitude (S : Finset ℕ) (a : ℕ → ℂ) (e k : ℕ)
    (χ : DirichletCharacter ℂ e) :
    bdhAmplitude S (fun n => if n.Coprime k then a n else 0) 1 e χ =
      bdhAmplitude S a k e χ := by
  unfold bdhAmplitude
  apply sum_congr rfl
  intro n _
  simp only [Nat.coprime_one_right_iff,if_true]
  split_ifs <;> simp

private theorem normalized_discrepancy_le_energy (N e k : ℕ) (d : MediumAtom) (T : ℝ)
    (he : 0 < e) (hN : N.Coprime e) :
    ‖(cofactorLowAtom d N k T).discrepancy e‖ ≤
      Real.sqrt (centeredEnergy d.alphaCarrier d.alpha e k) *
      Real.sqrt (centeredEnergy d.betaCarrier (fun m => lowBeta d T m / (T:ℂ)) e k) := by
  let C := (univ : Finset (DirichletCharacter ℂ e)).erase 1
  let A (χ : DirichletCharacter ℂ e) := bdhAmplitude d.alphaCarrier d.alpha k e χ
  let B (χ : DirichletCharacter ℂ e) :=
    bdhAmplitude d.betaCarrier (fun m => lowBeta d T m / (T:ℂ)) k e χ
  have hphi : 0 < (e.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr he
  rw [discrepancy_eq_nonprincipal_characters N (cofactorLowAtom d N k T) e he hN rfl]
  change ‖(∑ χ ∈ C, χ (N:ZMod e) *
    bdhAmplitude d.alphaCarrier (fun n => if n.Coprime k then d.alpha n else 0) 1 e χ *
    bdhAmplitude d.betaCarrier (fun m => if m.Coprime k then lowBeta d T m / (T:ℂ) else 0) 1 e χ)
      /(e.totient:ℂ)‖ ≤ _
  simp only [masked_amplitude]
  change ‖(∑ χ ∈ C, χ (N:ZMod e)*A χ*B χ)/(e.totient:ℂ)‖ ≤ _
  rw [norm_div,Complex.norm_natCast]
  have hcs := sum_mul_sq_le_sq_mul_sq C (fun χ => ‖A χ‖) (fun χ => ‖B χ‖)
  have hsA : 0 ≤ ∑ χ ∈ C, ‖A χ‖^2 := sum_nonneg fun _ _ => sq_nonneg _
  have hsB : 0 ≤ ∑ χ ∈ C, ‖B χ‖^2 := sum_nonneg fun _ _ => sq_nonneg _
  have hS : (∑ χ ∈ C, ‖A χ‖*‖B χ‖) ≤
      Real.sqrt (∑ χ ∈ C, ‖A χ‖^2) * Real.sqrt (∑ χ ∈ C, ‖B χ‖^2) := by
    have hh := Real.sqrt_le_sqrt hcs
    rw [Real.sqrt_sq (sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)),
      Real.sqrt_mul hsA] at hh
    exact hh
  rw [centeredEnergy_eq_characterSum _ _ k e he, centeredEnergy_eq_characterSum _ _ k e he]
  change _ ≤ Real.sqrt ((∑ χ ∈ C, ‖A χ‖^2)/(e.totient:ℝ)) *
    Real.sqrt ((∑ χ ∈ C, ‖B χ‖^2)/(e.totient:ℝ))
  calc
    _ ≤ (∑ χ ∈ C, ‖A χ‖*‖B χ‖)/(e.totient:ℝ) := by
      apply div_le_div_of_nonneg_right _ hphi.le
      refine (norm_sum_le _ _).trans ?_
      apply sum_le_sum
      intro χ _
      rw [norm_mul,norm_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)) (norm_nonneg _)
    _ ≤ (Real.sqrt (∑ χ ∈ C, ‖A χ‖^2)*Real.sqrt (∑ χ ∈ C, ‖B χ‖^2))/(e.totient:ℝ) :=
      div_le_div_of_nonneg_right hS hphi.le
    _ = _ := by
      rw [Real.sqrt_div hsA,Real.sqrt_div hsB,div_mul_div_comm,←pow_two,Real.sq_sqrt hphi.le]

/-- Exact return to the original far centered convolution. The removed
near contribution is paid as absolute mass; the BDH argument is applied
to a complete product, never to a moving interval. -/
theorem lowBetaFarCentered_cofactor_energy_le
    (N e k W : ℕ) (d : MediumAtom) (T : ℝ) (he : 0 < e)
    (hN : N.Coprime (e*k)) (hT : 0 < T) :
    ‖lowBetaFarCentered N (e*k) e W d T‖ ≤
      T * (Real.sqrt (centeredEnergy d.alphaCarrier d.alpha e k) *
        Real.sqrt (centeredEnergy d.betaCarrier (fun m => lowBeta d T m / (T:ℂ)) e k)) +
      2 * (∑ m ∈ d.betaCarrier, ∑ n ∈ d.alphaCarrier with Nat.dist (n*m) N ≤ W,
        ‖d.alpha n‖*‖lowBeta d T m‖) := by
  let K (x : ℕ) : ℂ := if x.Coprime (e*k) then
    (if Nat.ModEq e x N then 1 else 0) - 1/(e.totient:ℂ) else 0
  let F (n m : ℕ) : ℂ := d.alpha n * lowBeta d T m * K (n*m)
  let A := ∑ m ∈ d.betaCarrier, ∑ n ∈ d.alphaCarrier with W < Nat.dist (n*m) N, F n m
  let G := ∑ m ∈ d.betaCarrier, ∑ n ∈ d.alphaCarrier with Nat.dist (n*m) N ≤ W, F n m
  have hNe : N.Coprime e := (Nat.coprime_mul_iff_right.mp hN).1
  have hphi : (e.totient:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr he).ne'
  have hfar : lowBetaFarCentered N (e*k) e W d T = A := by
    unfold lowBetaFarCentered lowBetaFarCongruence lowBetaFarUnitMass
    simp only [sum_div,←sum_sub_distrib,sum_filter]
    unfold A
    simp only [sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro m _
    apply sum_congr rfl
    intro n _
    by_cases h : W < Nat.dist (n*m) N
    · simp only [if_pos h]
      by_cases hu : (n*m).Coprime (e*k)
      · by_cases hc : Nat.ModEq e (n*m) N
        · simp only [F,K,if_pos (And.intro hu hc),if_pos hu,if_pos hc]
          ring
        · simp only [F,K,if_neg (show ¬ ((n*m).Coprime (e*k) ∧ Nat.ModEq e (n*m) N) from fun h => hc h.2),if_pos hu,if_neg hc]
          ring
      · simp [F,K,hu]
    · simp [h]
  have hsum : A+G = ∑ n ∈ d.alphaCarrier, ∑ m ∈ d.betaCarrier, F n m := by
    unfold A G
    rw [←sum_add_distrib]
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl
    intro m _
    rw [sum_filter,sum_filter,←sum_add_distrib]
    apply sum_congr rfl
    intro n _
    by_cases h : W < Nat.dist (n*m) N
    · simp [h,not_le_of_gt h]
    · simp [h,le_of_not_gt h]
  have hfull : (T:ℂ)*(cofactorLowAtom d N k T).discrepancy e =
      ∑ n ∈ d.alphaCarrier, ∑ m ∈ d.betaCarrier, F n m := by
    rw [P3BActualMediumKernel.discrepancy_eq_finiteProductKernel _ N e rfl]
    simp only [mul_sum]
    apply sum_congr rfl
    intro n _
    apply sum_congr rfl
    intro m _
    have hmod : Nat.ModEq e (n*m) N → (n*m).Coprime e := by
      intro h
      rw [Nat.coprime_iff_gcd_eq_one,h.gcd_eq]
      exact Nat.coprime_iff_gcd_eq_one.mp hNe
    change (T:ℂ)*((if n.Coprime k then d.alpha n else 0) *
      (if m.Coprime k then lowBeta d T m/(T:ℂ) else 0) *
      finiteProductKernel e N (n*m)) = _
    unfold F K finiteProductKernel
    by_cases hn : n.Coprime k
    · by_cases hm : m.Coprime k
      · have hk : (n*m).Coprime k := Nat.coprime_mul_iff_left.mpr ⟨hn,hm⟩
        by_cases hu : (n*m).Coprime e
        · have hp := Nat.coprime_mul_iff_right.mpr ⟨hu,hk⟩
          rw [if_pos hn,if_pos hm,if_pos hu,if_pos hp]
          have hT0 : (T:ℂ) ≠ 0 := by exact_mod_cast hT.ne'
          field_simp
        · have hp : ¬ (n*m).Coprime (e*k) := fun h => hu (Nat.coprime_mul_iff_right.mp h).1
          simp only [if_pos hn,if_pos hm,if_neg hu,if_neg hp,if_neg (fun h => hu (hmod h)),zero_div,sub_zero,mul_zero]
      · have hk : ¬ (n*m).Coprime (e*k) := fun h =>
          hm (Nat.coprime_mul_iff_left.mp (Nat.coprime_mul_iff_right.mp h).2).2
        simp only [if_neg hm,if_neg hk,mul_zero,zero_mul]
    · have hk : ¬ (n*m).Coprime (e*k) := fun h =>
        hn (Nat.coprime_mul_iff_left.mp (Nat.coprime_mul_iff_right.mp h).2).1
      simp only [if_neg hn,if_neg hk,mul_zero,zero_mul]
  have hK (x : ℕ) : ‖K x‖ ≤ 2 := by
    unfold K
    by_cases hu : x.Coprime (e*k)
    · rw [if_pos hu]
      refine (norm_sub_le _ _).trans ?_
      have hrec : ‖(1:ℂ)/(e.totient:ℂ)‖ ≤ 1 := by
        rw [norm_div,norm_one,Complex.norm_natCast]
        exact (div_le_one (by exact_mod_cast Nat.totient_pos.mpr he)).mpr
          (by exact_mod_cast Nat.totient_pos.mpr he)
      have hI : ‖(if Nat.ModEq e x N then (1:ℂ) else 0)‖ ≤ 1 := by
        split_ifs <;> simp
      linarith only [hrec,hI]
    · simp [hu]
  have hG : ‖G‖ ≤ 2*(∑ m ∈ d.betaCarrier, ∑ n ∈ d.alphaCarrier with Nat.dist (n*m) N ≤ W,
      ‖d.alpha n‖*‖lowBeta d T m‖) := by
    unfold G
    refine (norm_sum_le _ _).trans ?_
    simp only [mul_sum]
    apply sum_le_sum
    intro m _
    refine (norm_sum_le _ _).trans ?_
    apply sum_le_sum
    intro n _
    unfold F
    rw [norm_mul,norm_mul,mul_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left (hK _) (by positivity)
  have hA : A = (T:ℂ)*(cofactorLowAtom d N k T).discrepancy e-G := by
    rw [hfull,←hsum,add_sub_cancel_right]
  rw [hfar,hA]
  refine (norm_sub_le _ _).trans (add_le_add ?_ hG)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hT]
  exact mul_le_mul_of_nonneg_left (normalized_discrepancy_le_energy N e k d T he hNe) hT.le

end
end ImbalancedChen.P3BActualTaggedSmoothRemainder
