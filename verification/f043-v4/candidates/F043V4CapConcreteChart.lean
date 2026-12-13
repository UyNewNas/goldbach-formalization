import ImbalancedChen.F043V4CapPayment
import ImbalancedChen.F043V4CapChartCover

/-! F043.9.rev1: concrete original dyadic chart bank and finite
payment on that bank. All endpoints concern the original labelled
prime coordinates. The remaining outer caller must bind the physical
source, cutoff smoothness and uniform asymptotic parameters. -/
namespace ImbalancedChen.Part3.F043V4
noncomputable section
open Classical Finset
open scoped BigOperators

def capChartHeight (X : ℕ) : ℕ := Nat.log 2 X + 1

theorem capChartHeight_covers (k P X : ℕ)
    (t : Fin k → Fin (P+1)) (ht : t ∈ labelledPrimeTuples k P)
    (hX : labelledProduct t ≤ X) :
    (∀ s : Fin k, 2 ≤ ((t s).val : ℝ) / (2 : ℝ)^((1:ℤ)-1)) ∧
    (∀ s : Fin k, ((t s).val : ℝ) /
      (2 : ℝ)^((1:ℤ)-1+(capChartHeight X:ℤ)) ≤ 1) := by
  have hp : ∀ s : Fin k, Nat.Prime (t s).val := (Finset.mem_filter.mp ht).2
  have hpos : 0 < labelledProduct t :=
    Finset.prod_pos (fun s _ => (hp s).pos)
  have hx : 1 ≤ X := by omega
  have hpow : X < 2^(capChartHeight X) := by
    unfold capChartHeight
    apply Nat.lt_pow_succ_log_self <;> omega
  constructor
  · intro s
    simpa using (show (2:ℝ) ≤ ((t s).val : ℝ) by exact_mod_cast (hp s).two_le)
  · intro s
    have hd : (t s).val ∣ labelledProduct t :=
      Finset.dvd_prod_of_mem (fun s => (t s).val) (Finset.mem_univ s)
    have hle : (t s).val ≤ X := (Nat.le_of_dvd hpos hd).trans hX
    have hleR : ((t s).val : ℝ) ≤ (2:ℝ)^(capChartHeight X) := by
      exact_mod_cast hle.trans hpow.le
    simpa only [sub_self, zero_add, zpow_natCast] using
      (div_le_one (pow_pos (by norm_num : (0:ℝ)<2) _)).mpr hleR

theorem capChartBank_card (k X : ℕ) :
    (Fintype.piFinset (fun _ : Fin k => range (capChartHeight X))).card =
      (capChartHeight X)^k := by
  simp [Fintype.card_piFinset]

/-- The terminal finite error now consumes the actual chart count,
rather than a caller-supplied estimate for the number of residual tuples.
The smooth dyadic partition is independent of Q and rho. -/
theorem capOriginal_concreteChart_payment
    (k P N X J : ℕ) (Q : Finset ℕ) (rho : ℕ → ℝ)
    (i : Fin k) (R Δ : ℝ) (χ ψ : ℝ → ℝ)
    (W : (Fin k → Fin (P+1)) → ℝ)
    (hN : N ≠ 0) (hNX : N ≤ X)
    (hR : 0 ≤ R) (hΔ : 0 ≤ Δ) (hΔhi : Δ ≤ 1/2)
    (hlo : ∀ x < R-Δ*R, χ x = 1)
    (hhi : ∀ x > R+Δ*R, χ x = 0)
    (hχ : ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1)
    (ψlo : ∀ s ≤ 1, ψ s = 1) (ψhi : ∀ s ≥ 2, ψ s = 0)
    {M Cρ r : ℝ} (hM : 0 ≤ M) (hCρ : 0 ≤ Cρ) (hr : 0 < r)
    (hW : ∀ t, |W t| ≤ M)
    (hQ : Q ⊆ Ioc 0 X)
    (hρ : ∀ q ∈ Q, |rho q| ≤ Cρ * (q.divisors.card : ℝ)^J)
    (hgeom : ∀ t ∈ labelledPrimeTuples k P, W t ≠ 0 →
      (∀ s, r ≤ ((t s).val : ℝ)) ∧ labelledProduct t ≤ X) :
    |primeProductSignedError k P N Q rho (fun t => W t * capSharp i R t) -
      primeProductSignedError k P N Q rho (fun t => W t * χ ((t i).val : ℝ))| ≤
      Real.sqrt (((capChartHeight X : ℝ)^k *
        ((4*Δ+1/r)*((5:ℝ)^k*X)))*M^2*
        (5*Cρ^2*(X:ℝ)*(1+Real.log X)^(capMomentLogOrder k J))) +
      M*(N.divisors.card:ℝ)^k *
        (SignedModulusPayment.modulusMass Q (fun q => (rho q : ℂ)) +
          SignedModulusPayment.meanMass Q (fun q => (rho q : ℂ))) := by
  let H := capChartHeight X
  let K : ℝ := (H:ℝ)^k*((4*Δ+1/r)*((5:ℝ)^k*X))
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hCount := capEffective_count_chart_cover k P i R Δ χ ψ 1 H W
    hR hΔ hΔhi ψlo ψhi hr (Nat.cast_nonneg X)
    (fun t ht hw => ⟨(hgeom t ht hw).1, by exact_mod_cast (hgeom t ht hw).2⟩)
    (fun t ht hw => (capChartHeight_covers k P X t ht (hgeom t ht hw).2).1)
    (fun t ht hw => (capChartHeight_covers k P X t ht (hgeom t ht hw).2).2)
  have hCount' : (((capBand k P i R (Δ*R)).filter
      (fun t => capResidual i R χ W t ≠ 0)).card : ℝ) ≤ K := by
    dsimp only at hCount
    simpa only [H,K,capChartBank_card,Nat.cast_pow] using hCount
  have hprod : ∀ t ∈ capBand k P i R (Δ*R), capResidual i R χ W t ≠ 0 →
      1 ≤ labelledProduct t ∧ labelledProduct t ≤ X := by
    intro t ht hw
    have hp : t ∈ labelledPrimeTuples k P := (Finset.mem_filter.mp ht).1
    have hprime : ∀ s : Fin k, Nat.Prime (t s).val := (Finset.mem_filter.mp hp).2
    have hpos : 0 < labelledProduct t :=
      Finset.prod_pos (fun s _ => (hprime s).pos)
    exact ⟨hpos,(hgeom t hp (mul_ne_zero_iff.mp hw).1).2⟩
  exact capOriginal_payment k P N X J Q rho i R (Δ*R) χ W
    hN hNX (mul_nonneg hΔ hR) hlo hhi hχ hM hCρ hK hW hQ hρ hCount' hprod

#print axioms capChartHeight_covers
#print axioms capChartBank_card
#print axioms capOriginal_concreteChart_payment
end
end ImbalancedChen.Part3.F043V4
