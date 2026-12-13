import ImbalancedChen.F043V4CapEulerDeriv

/-! F043.9.rev1: the same explicit smooth cutoff used by the signed
payment also has uniform polylogarithmic Euler derivatives. The width
exponent is fixed before the Mellin height. This is a caller interface,
not yet the frozen family's actual mixed-weight binding. -/
namespace ImbalancedChen.Part3.F043V4
noncomputable section
open Classical Filter Finset
open scoped Topology ContDiff BigOperators

theorem capRelativeWidth_pos_le_half (A j N : ℕ)
    (hlog : 2 ≤ Real.log (N:ℝ)) :
    0 < capRelativeWidth A j N ∧ capRelativeWidth A j N ≤ 1/2 := by
  have hl : 0 < Real.log (N:ℝ) := by linarith
  have h1 : 1 ≤ Real.log (N:ℝ) := by linarith
  have he : 1 ≤ 2*capWidthHalfOrder A j := by unfold capWidthHalfOrder; omega
  have hp : (2:ℝ) ≤ (Real.log (N:ℝ))^(2*capWidthHalfOrder A j) := by
    calc
      _ ≤ Real.log (N:ℝ) := hlog
      _ = (Real.log (N:ℝ))^1 := by simp
      _ ≤ _ := pow_le_pow_right₀ h1 he
  unfold capRelativeWidth
  exact ⟨one_div_pos.mpr (pow_pos hl _), (div_le_iff₀ (pow_pos hl _)).mpr (by linarith)⟩

/-- Same width, same real cap, and a constant independent of R and N.
The derivative order is fixed before taking any eventual threshold. -/
theorem capExplicitSmooth_euler_logBound (A j n : ℕ) :
    ∃ K : ℝ, 0≤K ∧ ∀ N : ℕ, 2≤Real.log (N:ℝ) →
      ∀ R x : ℝ, 0<R →
      |capEulerIter n (capSmoothCut R (capRelativeWidth A j N*R)) x| ≤
      K*(Real.log (N:ℝ))^(2*capWidthHalfOrder A j*n) := by
  obtain ⟨K,hK,hbound⟩ := capSmoothCut_euler_bound n
  refine ⟨K,hK,?_⟩
  intro N hlog R x hR
  obtain ⟨hΔ,hΔhi⟩ := capRelativeWidth_pos_le_half A j N hlog
  have h := hbound R (capRelativeWidth A j N) x hR hΔ hΔhi
  rw [mul_comm R (capRelativeWidth A j N)] at h
  have hl : 0 < Real.log (N:ℝ) := by linarith
  calc
    _ ≤ K/(capRelativeWidth A j N)^n := h
    _ = _ := by
      unfold capRelativeWidth
      rw [div_pow,one_pow,div_div_eq_mul_div,div_one,← pow_mul]

/-- The common cutoff's error and all derivative bounds use one
eventual threshold, uniform over licensed finite signed queries. -/
theorem eventually_capOriginal_smoothEuler
    (C k J m A : ℕ) (hC : 1≤C)
    {c a θ M Cρ : ℝ} (hc : 0<c) (ha : 0<a)
    (hθ0 : 0≤θ) (hθ1 : θ<1) (hM : 0≤M) (hCρ : 0≤Cρ)
    (epsilon : ℝ) (hepsilon : 0<epsilon) :
    ∃ K : ℕ→ℝ, (∀ n, 0≤K n) ∧
      ∀ᶠ N : ℕ in atTop, ∀ P : ℕ, ∀ Q : Finset ℕ, ∀ rho : ℕ→ℝ,
        ∀ i : Fin k, ∀ R : ℝ, ∀ W : (Fin k→Fin (P+1))→ℝ,
        0<R →
        Q ⊆ Ioc 0 (Nat.floor ((N:ℝ)^θ)) →
        (∀ q∈Q, |rho q|≤Cρ*(q.divisors.card:ℝ)^J) →
        (∀ t, |W t|≤M*(Real.log (N:ℝ))^m) →
        (∀ t∈labelledPrimeTuples k P, W t≠0 →
          (∀ s, c*(N:ℝ)^a≤((t s).val:ℝ)) ∧ labelledProduct t≤C*N) →
        let j := capPhysicalLogOrder k J m
        let d := capRelativeWidth A j N * R
        ContDiff ℝ ∞ (capSmoothCut R d) ∧
        (∀ n x, |capEulerIter n (capSmoothCut R d) x| ≤
          K n*(Real.log (N:ℝ))^(2*capWidthHalfOrder A j*n)) ∧
        |primeProductSignedError k P N Q rho (fun t=>W t*capSharp i R t) -
          primeProductSignedError k P N Q rho
            (fun t=>W t*capSmoothCut R d ((t i).val:ℝ))| ≤
          epsilon*(N:ℝ)/(Real.log (N:ℝ))^A := by
  let j := capPhysicalLogOrder k J m
  choose K hK hder using (fun n => capExplicitSmooth_euler_logBound A j n)
  refine ⟨K,hK,?_⟩
  have hlog2 : ∀ᶠ N : ℕ in atTop, 2≤Real.log (N:ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  filter_upwards [eventually_capOriginal_explicitSmooth C k J m A hC
    hc ha hθ0 hθ1 hM hCρ epsilon hepsilon,hlog2] with N hpay hlog
  intro P Q rho i R W hR hQ hρ hW hgeom
  obtain ⟨hs,he⟩ := hpay P Q rho i R W hR hQ hρ hW hgeom
  exact ⟨hs,fun n x => hder n N hlog R x hR,he⟩

#print axioms capRelativeWidth_pos_le_half
#print axioms capExplicitSmooth_euler_logBound
#print axioms eventually_capOriginal_smoothEuler
end
end ImbalancedChen.Part3.F043V4
