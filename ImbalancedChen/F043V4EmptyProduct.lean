import ImbalancedChen.F043V4CapPhysicalScale

/-! F043.1.rev1: empty original prime word. Its actual complete
product is 1, not an HB chart, and the nonzero difference is N-1.
This does not strengthen the nonempty-weight theorem. -/
namespace ImbalancedChen.Part3.F043V4
noncomputable section
open Classical Finset Filter
open scoped BigOperators Topology

def capEmptyTuple (P : ℕ) : Fin 0 → Fin (P+1) := fun i => Fin.elim0 i

theorem capEmptyProduct_exact (P N : ℕ) (Q : Finset ℕ) (rho : ℕ→ℝ)
    (W : (Fin 0→Fin (P+1))→ℝ) :
    primeProductSignedError 0 P N Q rho W =
      W (capEmptyTuple P)*capKernel N Q rho 1 := by
  have hs : labelledPrimeTuples 0 P = {capEmptyTuple P} := by
    ext t
    have ht : t = capEmptyTuple P := funext fun i => Fin.elim0 i
    subst t
    simp [labelledPrimeTuples]
    exact Subsingleton.elim _ _
  rw [pp_eq_capKernel_sum,hs,Finset.sum_singleton]
  simp [labelledProduct]

theorem capEmptyProduct_finite (P N J : ℕ) (Q : Finset ℕ) (rho : ℕ→ℝ)
    (W : (Fin 0→Fin (P+1))→ℝ)
    (hN : 1<N) {Cρ : ℝ} (hCρ : 0≤Cρ)
    (hρ : ∀ q∈Q, |rho q|≤Cρ*(q.divisors.card:ℝ)^J) :
    |primeProductSignedError 0 P N Q rho W| ≤
      |W (capEmptyTuple P)| *
        (Cρ*((N-1).divisors.card:ℝ)^(J+1) +
          SignedModulusPayment.meanMass Q (fun q => (rho q:ℂ))) := by
  let r : ℕ→ℂ := fun q => (rho q:ℂ)
  have hr : ∀ q∈Q, ‖r q‖≤Cρ*(q.divisors.card:ℝ)^J := by
    intro q hq
    simpa [r,Real.norm_eq_abs] using hρ q hq
  have hrow := SignedModulusPayment.signedRow_norm_le Q r J hCρ hr 1 N
  have hn : (1:ℕ)≠N := by omega
  have hd : Nat.dist 1 N = N-1 := by unfold Nat.dist; omega
  have hrow' : ‖capPhysicalRow N Q r 1‖ ≤
      Cρ*((N-1).divisors.card:ℝ)^(J+1) +
        SignedModulusPayment.coprimeMeanMass Q r 1 := by
    simpa [capPhysicalRow,hn,hd] using hrow
  have hb : |capKernel N Q rho 1| ≤
      Cρ*((N-1).divisors.card:ℝ)^(J+1) + SignedModulusPayment.meanMass Q r := by
    rw [← Real.norm_eq_abs,← Complex.norm_real,capKernel_real_binding]
    exact hrow'.trans (add_le_add le_rfl (SignedModulusPayment.coprimeMeanMass_le Q r 1))
  rw [capEmptyProduct_exact,abs_mul]
  exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)

/-- Uniform empty-product payment with the very same coefficient in
count and mean. A linear cover for moduli suffices for this degenerate
branch; the actual physical support is narrower. -/
theorem eventually_capEmptyProduct_logAccuracy
    (J m A : ℕ) {M Cρ : ℝ} (hM : 0≤M) (hCρ : 0≤Cρ)
    (epsilon : ℝ) (hepsilon : 0<epsilon) :
    ∀ᶠ N : ℕ in atTop, ∀ P : ℕ, ∀ Q : Finset ℕ, ∀ rho : ℕ→ℝ,
      ∀ W : (Fin 0→Fin (P+1))→ℝ,
      Q⊆Ioc 0 N →
      (∀ q∈Q, |rho q|≤Cρ*(q.divisors.card:ℝ)^J) →
      |W (capEmptyTuple P)|≤M*(Real.log (N:ℝ))^m →
      |primeProductSignedError 0 P N Q rho W|≤
        epsilon*(N:ℝ)/(Real.log (N:ℝ))^A := by
  obtain ⟨D,hD,hdiv⟩ := capDiagonalMultiplicity_subpower (J+1) (δ:=1/2) (by norm_num)
  let b : ℕ := 2*2^J
  filter_upwards [ImbalancedChen.eventually_powerLog_le_logAccuracy (M*Cρ*D)
    (1/2) m A (by norm_num) (epsilon/2) (half_pos hepsilon),
    ImbalancedChen.eventually_powerLog_le_logAccuracy (M*Cρ*(2:ℝ)^b)
    0 (m+b) A (by norm_num) (epsilon/2) (half_pos hepsilon),
    ImbalancedChen.eventually_one_le_nat_log, eventually_ge_atTop (2:ℕ)]
    with N hfirst hsecond hlog hN
  intro P Q rho W hQ hρ hW
  let r : ℕ→ℂ := fun q => (rho q:ℂ)
  have hr : ∀ q∈Q, ‖r q‖≤Cρ*(q.divisors.card:ℝ)^J := by
    intro q hq
    simpa [r,Real.norm_eq_abs] using hρ q hq
  have hn1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hfloor : Q⊆Ioc 0 (Nat.floor (N:ℝ)) := by simpa using hQ
  obtain ⟨_,hmean⟩ := ProperPowerLogSaving.modulus_masses_le_divisor_moments J Q r hCρ hn1 hfloor hr
  have hdiv' : ((N-1).divisors.card:ℝ)^(J+1)≤D*(N:ℝ)^(1/2:ℝ) := by
    refine (hdiv (N-1) (by omega)).trans ?_
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le N 1) (by norm_num)) hD.le
  have hmean' : SignedModulusPayment.meanMass Q r ≤ Cρ*(2:ℝ)^b*(Real.log (N:ℝ))^b := by
    calc
      _ ≤ Cρ*(1+Real.log (N:ℝ))^b := hmean
      _ ≤ Cρ*(2*Real.log (N:ℝ))^b :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) b) hCρ
      _ = _ := by rw [mul_pow]; ring
  have hmass0 : 0≤Cρ*((N-1).divisors.card:ℝ)^(J+1) + SignedModulusPayment.meanMass Q r :=
    add_nonneg (by positivity) (SignedModulusPayment.meanMass_nonneg Q r)
  have hW0 : 0≤M*(Real.log (N:ℝ))^m := by positivity
  have hfirst' := hfirst
  rw [Real.rpow_zero, mul_one] at hsecond
  calc
    _ ≤ _ := capEmptyProduct_finite P N J Q rho W (by omega) hCρ hρ
    _ ≤ (M*(Real.log (N:ℝ))^m) *
        (Cρ*(D*(N:ℝ)^(1/2:ℝ)) + Cρ*(2:ℝ)^b*(Real.log (N:ℝ))^b) :=
      mul_le_mul hW (add_le_add (mul_le_mul_of_nonneg_left hdiv' hCρ) hmean') hmass0 hW0
    _ = (M*Cρ*D)*(N:ℝ)^(1/2:ℝ)*(Real.log (N:ℝ))^m +
        (M*Cρ*(2:ℝ)^b)*(Real.log (N:ℝ))^(m+b) := by rw [pow_add]; ring
    _ ≤ (epsilon/2)*(N:ℝ)/(Real.log (N:ℝ))^A +
        (epsilon/2)*(N:ℝ)/(Real.log (N:ℝ))^A := add_le_add hfirst' hsecond
    _ = _ := by ring

#print axioms capEmptyProduct_exact
#print axioms capEmptyProduct_finite
#print axioms eventually_capEmptyProduct_logAccuracy
end
end ImbalancedChen.Part3.F043V4
