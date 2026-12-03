import ImbalancedChen.P3BSharpTwoLongRough
import ImbalancedChen.Part3BrunBudget
import ImbalancedChen.Part3BrunScalarBounds

/-! For moduli up to N^(3/5), the sharp two-long completion
cost has exponent 9/10. The short mass, Brun divisor support,
and retained profile variation can be paid within this strict margin.
The primitive mean requires a joint mass bound, not independent
bounds for the two long endpoints and the short mass. -/
namespace ImbalancedChen.P3BSharpTwoLongReserve

noncomputable section
open Classical Filter Finset Part3 P3BSharpTwoLongRough P3BSharpTwoLongMellin
open scoped BigOperators Topology
open BrunScalarBounds

theorem eventually_twoLongJointSignedError_logAccuracy_of_mass_exponent
    (A K : ℕ) (C : ℝ) (hC : 0 ≤ C)
    {s : ℝ} (hs : s < 1/10) :
    ∀ᶠ N : ℕ in atTop, ∀ (Q : Finset ℕ) (rho : ℕ → ℂ)
      (L H M V z : ℕ) (S P : Finset ℕ) (alpha f g : ℕ → ℂ),
      Q ⊆ Ioc 0 (Nat.floor ((N : ℝ)^(3/5 : ℝ))) →
      (∀ q ∈ Q, N.Coprime q) → (∀ q ∈ Q, ‖rho q‖ ≤ 1) →
      1 ≤ z → (z : ℝ) ≤ (N : ℝ) ^ (2 / (Real.log (Real.log N))^3) →
      (∀ p ∈ P, p.Prime ∧ p ≤ z) →
      (∀ n ∈ Ioc L H, ‖f n‖ ≤ 1) →
      (∀ n ∈ Ioc M V, ‖g n‖ ≤ 1) →
      intervalVariation L H f * intervalVariation M V g ≤ C * Real.log (N : ℝ)^K →
      (∑ m ∈ S, ‖alpha m‖) ≤ (N : ℝ)^s →
      (∑ m ∈ S, ‖alpha m‖) * (H : ℝ) * (V : ℝ) ≤ C * (N : ℝ) * Real.log (N : ℝ)^K →
      ‖twoLongJointSignedError Q S (Ioc L H) (Ioc M V) N rho
        (fun m n v => alpha m * f n * g v *
          ((brunRoughIndicator P n * brunRoughIndicator P v : ℤ) : ℂ))‖ ≤
          (N : ℝ) / Real.log (N : ℝ)^A := by
  obtain ⟨Cw, _, hW⟩ := exists_eventually_prime_harmonic_le_logLog
  have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop

  let eta : ℝ := (1/10 - s)/4
  have heta : 0 < eta := by dsimp [eta]; linarith
  let power : ℝ := s + 2*eta + 9/10
  have hpower : 0 < 1 - power := by dsimp [power, eta]; linarith
  filter_upwards [ht.eventually hW,
    ht.eventually (eventually_brun_support_le_rpow eta heta),
    ht.eventually (eventually_brun_factorial_logAccuracy ((A+K+2 : ℕ) : ℝ) Cw),
    ht.eventually (eventually_const_mul_log_rpow_le_rpow (512*(C+2)) ((A+K+5 : ℕ) : ℝ)
      (1 - power) hpower),
    ht.eventually (Real.tendsto_log_atTop.eventually_ge_atTop (128*C)),
    ht.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 1),
    ht.eventually ((Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 2),
    eventually_ge_atTop (2 : ℕ)] with N hW hZ hFact hPower hPay hLog hLL hN
  intro Q rho L H M V z S P alpha f g hQ hCoprime hCoeff hz hzx hP hf hg hVar hJ hHV
  let x : ℝ := N
  let l := Real.log x
  let h := brunRank x
  let R := Nat.floor (x ^ (3/5 : ℝ))
  let J := ∑ m ∈ S, ‖alpha m‖
  let E := 1 / l ^ (A+K+2)
  have hx1 : 1 ≤ x := by
    change (1:ℝ) ≤ (N:ℝ)
    exact_mod_cast (show 1 ≤ N by omega)
  have hx : 0 < x := zero_lt_one.trans_le hx1
  have hl1 : 1 ≤ l := hLog
  have hl : 0 < l := zero_lt_one.trans_le hl1
  have hLL' : 2 ≤ Real.log (Real.log x) := hLL
  have hexp : 2 / (Real.log (Real.log x))^3 ≤ 1 := by
    apply (div_le_iff₀ (by positivity)).mpr
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hLL' 3
    linarith
  have hzx' : (z : ℝ) ≤ x := hzx.trans
    ((Real.rpow_le_rpow_of_exponent_le hx1 hexp).trans_eq (Real.rpow_one x))
  have hWP : (∑ p ∈ P, (p : ℝ)⁻¹) ≤ Cw * Real.log (Real.log x) := by
    apply hW
    intro p hp
    obtain ⟨hp', hpz⟩ := hP p hp
    exact AnalyticNumberTheory.Mertens.mem_primesUpTo.mpr ⟨hp', hpz.trans
      ((Nat.le_floor_iff hx.le).mpr hzx')⟩
  have hE : (∑ p ∈ P, (p : ℝ)⁻¹) ^ (h+1) / (h+1).factorial ≤ E := by
    have h0 := hFact _ (sum_nonneg fun _ _ => by positivity) hWP
    rw [Real.rpow_neg hl.le, Real.rpow_natCast, ← one_div] at h0
    exact h0
  have hE0 : 0 ≤ E := by positivity
  have hE1 : E ≤ 1 := by
    exact div_le_one_of_le₀ (one_le_pow₀ hl1) (by positivity)
  have hZ1 : (z : ℝ)^(h+1) ≤ x^eta := by
    simpa only [Nat.cast_pow] using hZ z hzx
  have hZ0 : (z : ℝ)^h ≤ x^eta :=
    (pow_le_pow_right₀ (Nat.one_le_cast.mpr hz) (Nat.le_succ h)).trans hZ1
  have hR1 : (1 : ℝ) ≤ R := by
    exact_mod_cast (Nat.le_floor (show ((1 : ℕ):ℝ) ≤ x ^ (3/5 : ℝ) by
      simpa using Real.one_le_rpow hx1 (by norm_num)))
  have hR : (R : ℝ) ≤ x^(3/5 : ℝ) := by
    exact Nat.floor_le (by positivity)
  have hRx : (R : ℝ) ≤ x := hR.trans
    ((Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (3/5:ℝ) ≤ 1)).trans_eq
      (Real.rpow_one x))
  have hlogR0 : 0 ≤ Real.log R := Real.log_nonneg hR1
  have hlogR : 1+Real.log R ≤ 2*l := by
    have h0 := Real.log_le_log (zero_lt_one.trans_le hR1) hRx
    linarith only [h0, hl1]
  have hRpow : (R : ℝ)*Real.sqrt R ≤ x^(9/10 : ℝ) := by
    calc
      _ ≤ x^(3/5:ℝ) * Real.sqrt (x^(3/5:ℝ)) :=
        mul_le_mul hR (Real.sqrt_le_sqrt hR) (Real.sqrt_nonneg _) (by positivity)
      _ = _ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx.le, ← Real.rpow_add hx]
        norm_num
  have hCompletion : 8 * (R : ℝ) * Real.sqrt R * (1+Real.log R)^5 ≤
      256 * x^(9/10:ℝ) * l^5 := by
    calc
      _ = 8*((R:ℝ)*Real.sqrt R)*(1+Real.log R)^5 := by ring
      _ ≤ 8*x^(9/10:ℝ)*(2*l)^5 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hRpow (by norm_num))
          (pow_le_pow_left₀ (by linarith only [hlogR0]) hlogR 5) (by positivity) (by positivity)
      _ = _ := by ring
  let F := intervalVariation L H f * intervalVariation M V g * ((z:ℝ)^h)^2 +
    2 * ((z:ℝ)^(h+1))^2
  have hF0 : 0 ≤ F := by
    dsimp [F]
    exact add_nonneg (mul_nonneg (mul_nonneg (intervalVariation_nonneg _ _ _)
      (intervalVariation_nonneg _ _ _)) (sq_nonneg _)) (mul_nonneg (by norm_num) (sq_nonneg _))
  have hF : F ≤ (C+2)*l^K*(x^eta)^2 := by
    calc
      _ ≤ C*l^K*(x^eta)^2 + 2*(x^eta)^2 := by
        dsimp [F]
        exact add_le_add
          (mul_le_mul hVar (pow_le_pow_left₀ (by positivity) hZ0 2) (by positivity) (by positivity))
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hZ1 2) (by norm_num))
      _ = (C*l^K+2)*(x^eta)^2 := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have h0 : 1 ≤ l^K := one_le_pow₀ hl1
        nlinarith only [h0]
  have hFirst : J * (F * (8*(R:ℝ)*Real.sqrt R*(1+Real.log R)^5)) ≤
      256*(C+2)*l^(K+5)*x^power := by
    calc
      _ ≤ x^s*(((C+2)*l^K*(x^eta)^2)*(256*x^(9/10:ℝ)*l^5)) :=
        mul_le_mul hJ (mul_le_mul hF hCompletion (by positivity) (by positivity))
          (mul_nonneg hF0 (by positivity)) (by positivity)
      _ = 256*(C+2)*l^(K+5)*(x^s*(x^eta)^2*x^(9/10:ℝ)) := by
        rw [pow_add]
        ring
      _ = _ := by
        have hZpow : (x^eta)^2 = x^(2*eta) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
          congr 1
          ring
        rw [hZpow, ← Real.rpow_add hx, ← Real.rpow_add hx]
  have hFirstPay : 256*(C+2)*l^(K+5)*x^power ≤ (x/l^A)/2 := by
    have h0 : 512*(C+2)*l^(A+K+5) ≤ x^(1-power) := by
      simpa only [Real.rpow_natCast] using hPower
    have h1 := mul_le_mul_of_nonneg_right h0 (by positivity : 0 ≤ x^power)
    rw [← Real.rpow_add hx] at h1
    rw [sub_add_cancel, Real.rpow_one] at h1
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    apply (le_div_iff₀ (pow_pos hl A)).mpr
    calc
      _ = (512*(C+2)*l^(A+K+5))*x^power := by
        simp only [pow_add]
        ring
      _ ≤ _ := h1
  have hMean : J * (16*(H:ℝ)*(V:ℝ)*E*(1+E)*(1+Real.log R)) ≤
      (x/l^A)/2 := by
    calc
      _ = 16*(J*(H:ℝ)*(V:ℝ))*E*(1+E)*(1+Real.log R) := by ring
      _ ≤ 16*(J*(H:ℝ)*(V:ℝ))*E*2*(2*l) := by
        gcongr
        linarith only [hE1]
      _ = 64*(J*(H:ℝ)*(V:ℝ))*E*l := by ring
      _ ≤ 64*(C*x*l^K)*E*l := by
        gcongr
      _ = (64*C/l)*(x/l^A) := by
        dsimp [E]
        simp only [pow_add]
        field_simp
      _ ≤ (1/2)*(x/l^A) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact (div_le_iff₀ hl).mpr (by linarith only [hPay])
      _ = _ := by ring
  have hRnat : 1 ≤ R := by exact_mod_cast hR1
  have hBase := norm_twoLongJointSignedError_Ioc_rough_le N R L H M V z h Q S P
    rho alpha f g hRnat hQ hCoprime hCoeff hz hP (brunRank_even x) hf hg hE
  refine hBase.trans ?_
  change J * (F * (8*(R:ℝ)*Real.sqrt R*(1+Real.log R)^5) +
    16*(H:ℝ)*(V:ℝ)*E*(1+E)*(1+Real.log R)) ≤ x/l^A
  rw [mul_add]
  exact (add_le_add (hFirst.trans hFirstPay) hMean).trans_eq (by ring)

theorem eventually_twoLongJointSignedError_logAccuracy
    (A K : ℕ) (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ (Q : Finset ℕ) (rho : ℕ → ℂ)
      (L H M V z : ℕ) (S P : Finset ℕ) (alpha f g : ℕ → ℂ),
      Q ⊆ Ioc 0 (Nat.floor ((N : ℝ)^(3/5 : ℝ))) →
      (∀ q ∈ Q, N.Coprime q) → (∀ q ∈ Q, ‖rho q‖ ≤ 1) →
      1 ≤ z → (z : ℝ) ≤ (N : ℝ) ^ (2 / (Real.log (Real.log N))^3) →
      (∀ p ∈ P, p.Prime ∧ p ≤ z) →
      (∀ n ∈ Ioc L H, ‖f n‖ ≤ 1) →
      (∀ n ∈ Ioc M V, ‖g n‖ ≤ 1) →
      intervalVariation L H f * intervalVariation M V g ≤ C * Real.log (N : ℝ)^K →
      (∑ m ∈ S, ‖alpha m‖) ≤ (N : ℝ)^(1/20 : ℝ) →
      (∑ m ∈ S, ‖alpha m‖) * (H : ℝ) * (V : ℝ) ≤ C * (N : ℝ) * Real.log (N : ℝ)^K →
      ‖twoLongJointSignedError Q S (Ioc L H) (Ioc M V) N rho
        (fun m n v => alpha m * f n * g v *
          ((brunRoughIndicator P n * brunRoughIndicator P v : ℤ) : ℂ))‖ ≤
          (N : ℝ) / Real.log (N : ℝ)^A := by
  exact eventually_twoLongJointSignedError_logAccuracy_of_mass_exponent A K C hC (by norm_num : (1/20 : ℝ) < 1/10)

/-- Recover the compact attached specialization with its original signed carrier. -/
theorem eventually_actual_attached_twoLongJointSignedError_logAccuracy
    (A K : ℕ) (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ (e hPolicy epsilon : ℝ) (mesh : ℕ) (cap : ℕ → ℕ)
      (L H M V z : ℕ) (S P : Finset ℕ) (alpha f g : ℕ → ℂ),
      0 ≤ e → e ≤ 1/384 → epsilon ≤ e →
      1 ≤ z → (z : ℝ) ≤ (N : ℝ) ^ (2 / (Real.log (Real.log N))^3) →
      (∀ p ∈ P, p.Prime ∧ p ≤ z) →
      (∀ n ∈ Ioc L H, ‖f n‖ ≤ 1) →
      (∀ n ∈ Ioc M V, ‖g n‖ ≤ 1) →
      intervalVariation L H f * intervalVariation M V g ≤ C * Real.log (N : ℝ)^K →
      (∑ m ∈ S, ‖alpha m‖) ≤ (N : ℝ)^(1/20 : ℝ) →
      (∑ m ∈ S, ‖alpha m‖) * (H : ℝ) * (V : ℝ) ≤ C * (N : ℝ) * Real.log (N : ℝ)^K →
      let retain := fun T => actualExtendedThirdCompactUpperPolicy e hPolicy mesh T false
      let Q := attachedUpperModuli 1 thirdPrefixRho epsilon retain cap N
      let rho := fun q => (attachedUpperCoefficient 1 thirdPrefixRho epsilon retain cap N q : ℂ)
      ‖twoLongJointSignedError Q S (Ioc L H) (Ioc M V) N rho
        (fun m n v => alpha m * f n * g v *
          ((brunRoughIndicator P n * brunRoughIndicator P v : ℤ) : ℂ))‖ ≤
          (N : ℝ) / Real.log (N : ℝ)^A := by
  filter_upwards [eventually_twoLongJointSignedError_logAccuracy A K C hC,
    eventually_ge_atTop (2 : ℕ)] with N hLong hN
  intro e hPolicy epsilon mesh cap L H M V z S P alpha f g he he' heps
    hz hzx hP hf hg hVar hJ hHV retain Q rho
  let active := P3BActualAttachedCoarseCap.activeModuli e hPolicy epsilon mesh N cap
  have hSubset : active ⊆ Q := filter_subset _ _
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hGrow : (N : ℝ)^(299/500 : ℝ) ≤ (N : ℝ)^(3/5 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have hGeometry (q : ℕ) (hq : q ∈ active) :=
    P3BActualAttachedCoarseCap.activeModuli_geometry e hPolicy epsilon mesh N cap hN he he' heps hq
  let weight (m n v : ℕ) : ℂ := alpha m * f n * g v *
    ((brunRoughIndicator P n * brunRoughIndicator P v : ℤ) : ℂ)
  have heq : twoLongJointSignedError Q S (Ioc L H) (Ioc M V) N rho weight =
      twoLongJointSignedError active S (Ioc L H) (Ioc M V) N rho weight := by
    unfold twoLongJointSignedError
    symm
    apply sum_subset hSubset
    intro q hq hnot
    have hzero : attachedUpperCoefficient 1 thirdPrefixRho epsilon retain cap N q = 0 := by
      by_contra hnz
      exact hnot (mem_filter.mpr ⟨hq, hnz⟩)
    change (attachedUpperCoefficient 1 thirdPrefixRho epsilon retain cap N q : ℂ) * _ = 0
    rw [hzero, Complex.ofReal_zero, zero_mul]
  change ‖twoLongJointSignedError Q S (Ioc L H) (Ioc M V) N rho weight‖ ≤ _
  rw [heq]
  exact hLong active rho L H M V z S P alpha f g
    (fun q hq => mem_Ioc.mpr ⟨(hGeometry q hq).1, Nat.le_floor ((hGeometry q hq).2.2.2.2.trans hGrow)⟩)
    (fun q hq => (hGeometry q hq).2.2.1.symm) (fun q hq => (hGeometry q hq).2.2.2.1)
    hz hzx hP hf hg hVar hJ hHV

end
end ImbalancedChen.P3BSharpTwoLongReserve

