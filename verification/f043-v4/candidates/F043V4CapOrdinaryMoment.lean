import ImbalancedChen.Part3ProperPowerLogSaving

/-! F043.9.rev1: instantiate the ordinary divisor moments and the
same physical coefficient's mean mass, with explicit fixed exponents.
This file does not assume a new shifted-divisor estimate. -/
namespace ImbalancedChen.Part3.F043V4
noncomputable section
open Classical Finset
open scoped BigOperators
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

def capOrdinaryMoment (X r : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 X, (n.divisors.card : ℝ)^r

theorem capOrdinaryMoment_le (X r : ℕ) (hX : 1 ≤ X) :
    capOrdinaryMoment X r ≤ (X : ℝ) * (1 + Real.log X)^(2^r-1) := by
  have hsets : Icc 1 X = Ioc 0 X := by
    ext n
    simp only [mem_Icc, mem_Ioc]
    omega
  unfold capOrdinaryMoment
  rw [hsets]
  simpa only [Nat.floor_natCast, fouvryTau_two] using
    sum_fouvryTau_pow_le_real (k := 2) (by norm_num) r
      (show (1 : ℝ) ≤ X by exact_mod_cast hX)

theorem capMeanMass_le (Q : Finset ℕ) (rho : ℕ → ℂ) (J X : ℕ)
    (hX : 1 ≤ X) {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hQ : Q ⊆ Ioc 0 X)
    (hρ : ∀ q ∈ Q, ‖rho q‖ ≤ Cρ * (q.divisors.card : ℝ)^J) :
    SignedModulusPayment.meanMass Q rho ≤ Cρ * (1 + Real.log X)^(2*2^J) := by
  have hx : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hQ' : Q ⊆ Ioc 0 (Nat.floor (X : ℝ)) := by
    simpa only [Nat.floor_natCast] using hQ
  exact (ProperPowerLogSaving.modulus_masses_le_divisor_moments
    J Q rho hCρ hx hQ' hρ).2

/-- Fixed exponent for the mixed-moment plus squared-mean envelope.
The orders k and J are fixed before the cap's relative width. -/
def capMomentLogOrder (k J : ℕ) : ℕ :=
  max (max (2^(2*k)-1) (2^(4*(J+1))-1))
    (4*2^J + (2^k-1))

theorem capMomentLogOrder_bounds (k J : ℕ) :
    2^(2*k)-1 ≤ capMomentLogOrder k J ∧
    2^(4*(J+1))-1 ≤ capMomentLogOrder k J ∧
    4*2^J+(2^k-1) ≤ capMomentLogOrder k J := by
  unfold capMomentLogOrder
  exact ⟨(le_max_left _ _).trans (le_max_left _ _),
    (le_max_right _ _).trans (le_max_left _ _), le_max_right _ _⟩

set_option maxHeartbeats 1000000 in
/-- Pay the three ordinary-moment contributions at one common log order.
The second moment estimate is supplied by the exact finite mixed-row
reduction; this theorem does not assert the actual source binding. -/
theorem capMomentEnvelope_le (X k J : ℕ) (hX : 1 ≤ X)
    {Cρ M : ℝ} (hCρ : 0 ≤ Cρ) (hM : 0 ≤ M)
    (hmean : M ≤ Cρ * (1 + Real.log X)^(2*2^J)) :
    Cρ^2 * (capOrdinaryMoment X (2*k) +
      2 * capOrdinaryMoment X (4*(J+1))) +
      2*M^2*capOrdinaryMoment X k ≤
      5*Cρ^2*(X:ℝ)*(1 + Real.log X)^(capMomentLogOrder k J) := by
  let L : ℝ := 1 + Real.log X
  let H := capMomentLogOrder k J
  have hL : 1 ≤ L := by
    dsimp [L]
    have := Real.log_nonneg (show (1:ℝ) ≤ X by exact_mod_cast hX)
    linarith
  obtain ⟨h1,h2,h3⟩ := capMomentLogOrder_bounds k J
  have hpow (a : ℕ) (ha : a ≤ H) : L^a ≤ L^H :=
    pow_le_pow_right₀ hL ha
  have hm1 : capOrdinaryMoment X (2*k) ≤ (X:ℝ)*L^H :=
    (capOrdinaryMoment_le X (2*k) hX).trans
      (mul_le_mul_of_nonneg_left (hpow _ h1) (Nat.cast_nonneg _))
  have hm2 : capOrdinaryMoment X (4*(J+1)) ≤ (X:ℝ)*L^H :=
    (capOrdinaryMoment_le X (4*(J+1)) hX).trans
      (mul_le_mul_of_nonneg_left (hpow _ h2) (Nat.cast_nonneg _))
  have hmsq : M^2 ≤ Cρ^2*L^(4*2^J) := by
    calc
      _ ≤ (Cρ * L^(2*2^J))^2 := pow_le_pow_left₀ hM hmean 2
      _ = _ := by rw [mul_pow, ← pow_mul]; congr 1 <;> ring
  have hmk : 0 ≤ capOrdinaryMoment X k := by
    unfold capOrdinaryMoment
    exact Finset.sum_nonneg (fun _ _ => pow_nonneg (Nat.cast_nonneg _) _)
  have hm3 : M^2*capOrdinaryMoment X k ≤ Cρ^2*(X:ℝ)*L^H := by
    calc
      _ ≤ (Cρ^2*L^(4*2^J))*((X:ℝ)*L^(2^k-1)) :=
        mul_le_mul hmsq (capOrdinaryMoment_le X k hX) hmk (by positivity)
      _ = Cρ^2*(X:ℝ)*L^(4*2^J+(2^k-1)) := by rw [pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hpow _ h3) (by positivity)
  change Cρ^2 * (capOrdinaryMoment X (2*k) +
    2*capOrdinaryMoment X (4*(J+1))) + 2*M^2*capOrdinaryMoment X k ≤
    5*Cρ^2*(X:ℝ)*L^H
  have hp := mul_le_mul_of_nonneg_left
    (add_le_add hm1 (mul_le_mul_of_nonneg_left hm2 (by norm_num : (0:ℝ) ≤ 2)))
    (sq_nonneg Cρ)
  calc
    _ ≤ Cρ^2*((X:ℝ)*L^H + 2*((X:ℝ)*L^H)) +
        2*(Cρ^2*(X:ℝ)*L^H) := by
      rw [show 2*M^2*capOrdinaryMoment X k = 2*(M^2*capOrdinaryMoment X k) by ring]
      exact add_le_add hp (mul_le_mul_of_nonneg_left hm3 (by norm_num))
    _ = _ := by ring

#print axioms capOrdinaryMoment_le
#print axioms capMeanMass_le
#print axioms capMomentLogOrder_bounds
#print axioms capMomentEnvelope_le
end
end ImbalancedChen.Part3.F043V4
