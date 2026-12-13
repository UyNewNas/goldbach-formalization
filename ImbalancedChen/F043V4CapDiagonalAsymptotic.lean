import ImbalancedChen.Part3ProperPowerLogSaving

/-! F043.9.rev1: exact complete-product diagonal, using the original
physical modulus support, not the larger linear moment carrier.
The eventual threshold precedes the choice of the finite Q and rho.
The source's actual support and amplitude still require caller binding. -/
namespace ImbalancedChen.Part3.F043V4
noncomputable section
open Classical Finset Filter
open scoped BigOperators Topology
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

/-- The true labelled diagonal multiplicity has a fixed power reserve. -/
theorem capDiagonalMultiplicity_subpower (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 0 < N →
      (N.divisors.card : ℝ)^k ≤ C*(N:ℝ)^δ := by
  have hk : 1 ≤ (2:ℕ)^k := Nat.succ_le_of_lt (pow_pos (by decide : 0 < (2:ℕ)) k)
  obtain ⟨C,hC,hbound⟩ :=
    PolynomialResidueDivisorBound.fouvryTau_le_const_rpow (k := 2^k) hk hδ
  refine ⟨C,hC,fun N hN => ?_⟩
  have h := fouvryTau_pow_le 2 k hN.ne'
  rw [fouvryTau_two] at h
  exact (show (N.divisors.card:ℝ)^k ≤ (fouvryTau (2^k) N:ℝ) by
    exact_mod_cast h).trans (hbound N hN)

/-- Exact-product N payment for all permitted physical modulus subsets.
All constants and exponents precede the target and the original rho. -/
theorem eventually_capDiagonal_le_logAccuracy
    (k J m A : ℕ) {θ Cρ M : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hCρ : 0 ≤ Cρ) (hM : 0 ≤ M)
    (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    ∀ᶠ N : ℕ in atTop, ∀ (Q : Finset ℕ) (rho : ℕ → ℂ),
      Q ⊆ Ioc 0 (Nat.floor ((N:ℝ)^θ)) →
      (∀ q ∈ Q, ‖rho q‖ ≤ Cρ*(q.divisors.card:ℝ)^J) →
      M*(Real.log (N:ℝ))^m*(N.divisors.card:ℝ)^k *
        (SignedModulusPayment.modulusMass Q rho +
          SignedModulusPayment.meanMass Q rho) ≤
        epsilon*(N:ℝ)/(Real.log (N:ℝ))^A := by
  let δ : ℝ := (1-θ)/2
  let a : ℕ := 2^J-1
  let b : ℕ := 2*2^J
  let j : ℕ := max a b
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hθδ : θ+δ < 1 := by dsimp [δ]; linarith
  obtain ⟨D,hD,hdiv⟩ := capDiagonalMultiplicity_subpower k hδ
  let C : ℝ := M*D*Cρ*((2:ℝ)^a+(2:ℝ)^b)
  filter_upwards [ImbalancedChen.eventually_powerLog_le_logAccuracy
    C (θ+δ) (m+j) A hθδ epsilon hepsilon,
    ImbalancedChen.eventually_one_le_nat_log, eventually_ge_atTop (1:ℕ)]
    with N hpay hlog hN
  intro Q rho hQ hρ
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0<N by omega)
  have hn1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hR : 1 ≤ (N:ℝ)^θ := Real.one_le_rpow hn1 hθ0
  have hlog0 : 0 ≤ Real.log (N:ℝ) := zero_le_one.trans hlog
  have hL : 1 + Real.log ((N:ℝ)^θ) ≤ 2*Real.log (N:ℝ) := by
    rw [Real.log_rpow hn]
    have h := mul_le_mul_of_nonneg_right hθ1.le hlog0
    linarith
  have hL0 : 0 ≤ 1 + Real.log ((N:ℝ)^θ) := by
    have h := Real.log_nonneg hR
    linarith
  obtain ⟨hmod,hmean⟩ :=
    ProperPowerLogSaving.modulus_masses_le_divisor_moments J Q rho hCρ hR hQ hρ
  have ha : (Real.log (N:ℝ))^a ≤ (Real.log (N:ℝ))^j :=
    pow_le_pow_right₀ hlog (le_max_left _ _)
  have hb : (Real.log (N:ℝ))^b ≤ (Real.log (N:ℝ))^j :=
    pow_le_pow_right₀ hlog (le_max_right _ _)
  have hmod' : SignedModulusPayment.modulusMass Q rho ≤
      Cρ*(2:ℝ)^a*(N:ℝ)^θ*(Real.log (N:ℝ))^j := by
    calc
      _ ≤ Cρ*(N:ℝ)^θ*(1+Real.log ((N:ℝ)^θ))^a := hmod
      _ ≤ Cρ*(N:ℝ)^θ*(2*Real.log (N:ℝ))^a :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL0 hL a) (by positivity)
      _ = Cρ*(2:ℝ)^a*(N:ℝ)^θ*(Real.log (N:ℝ))^a := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ha (by positivity)
  have hmean' : SignedModulusPayment.meanMass Q rho ≤
      Cρ*(2:ℝ)^b*(N:ℝ)^θ*(Real.log (N:ℝ))^j := by
    calc
      _ ≤ Cρ*(1+Real.log ((N:ℝ)^θ))^b := hmean
      _ ≤ Cρ*(2*Real.log (N:ℝ))^b :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL0 hL b) hCρ
      _ = Cρ*(2:ℝ)^b*(Real.log (N:ℝ))^b := by rw [mul_pow]; ring
      _ ≤ Cρ*(2:ℝ)^b*(Real.log (N:ℝ))^j :=
        mul_le_mul_of_nonneg_left hb (by positivity)
      _ ≤ _ := by
        calc
          _ ≤ (Cρ*(2:ℝ)^b*(Real.log (N:ℝ))^j)*(N:ℝ)^θ :=
            le_mul_of_one_le_right (by positivity) hR
          _ = _ := by ring
  have hmass : SignedModulusPayment.modulusMass Q rho +
      SignedModulusPayment.meanMass Q rho ≤
      Cρ*((2:ℝ)^a+(2:ℝ)^b)*(N:ℝ)^θ*(Real.log (N:ℝ))^j := by
    calc
      _ ≤ _ := add_le_add hmod' hmean'
      _ = _ := by ring
  have hmass0 := add_nonneg (SignedModulusPayment.modulusMass_nonneg Q rho)
    (SignedModulusPayment.meanMass_nonneg Q rho)
  have hD' := hdiv N (by omega)
  calc
    _ ≤ (M*(Real.log (N:ℝ))^m*(D*(N:ℝ)^δ)) *
        (Cρ*((2:ℝ)^a+(2:ℝ)^b)*(N:ℝ)^θ*(Real.log (N:ℝ))^j) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hD' (by positivity))
        hmass hmass0 (by positivity)
    _ = C*(N:ℝ)^(θ+δ)*(Real.log (N:ℝ))^(m+j) := by
      dsimp [C]
      rw [Real.rpow_add hn,pow_add]
      ring
    _ ≤ _ := hpay

#print axioms capDiagonalMultiplicity_subpower
#print axioms eventually_capDiagonal_le_logAccuracy
end
end ImbalancedChen.Part3.F043V4
