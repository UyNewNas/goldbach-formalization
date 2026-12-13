import ImbalancedChen.F043V4CapPhysicalScale
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! F043.9.rev1: actual real smooth cutoffs on the ORIGINAL prime slots.
The width and radius are fixed before HB or Mellin. This module gives
an explicit C-infinity replacement and instantiates the proved physical
payment; uniform Euler derivative estimates and the frozen caller remain
separate obligations. -/
namespace ImbalancedChen.Part3.F043V4
noncomputable section
open Classical Finset Filter
open scoped BigOperators Topology ContDiff

/-- Fixed real profile for the existing original dyadic partition. -/
def capDyadicProfile (x : ℝ) : ℝ := Real.smoothTransition (2-x)

theorem capDyadicProfile_properties :
    ContDiff ℝ ∞ capDyadicProfile ∧
    (∀ s ≤ 1, capDyadicProfile s = 1) ∧
    (∀ s ≥ 2, capDyadicProfile s = 0) ∧
    (∀ s, capDyadicProfile s ∈ Set.Icc (0:ℝ) 1) := by
  refine ⟨?_,?_,?_,?_⟩
  · exact Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
  · intro s hs
    exact Real.smoothTransition.one_of_one_le (by linarith)
  · intro s hs
    exact Real.smoothTransition.zero_of_nonpos (by linarith)
  · intro s
    exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- Real cap with half-width d. The transition occurs only at R±d;
the function is evaluated on the original slot, never an HB occurrence. -/
def capSmoothCut (R d x : ℝ) : ℝ :=
  Real.smoothTransition ((R+d-x)/(2*d))

theorem capSmoothCut_contDiff (R d : ℝ) : ContDiff ℝ ∞ (capSmoothCut R d) := by
  exact Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub contDiff_id).div_const _)

theorem capSmoothCut_properties (R d : ℝ) (hd : 0<d) :
    (∀ x ≤ R-d, capSmoothCut R d x=1) ∧
    (∀ x ≥ R+d, capSmoothCut R d x=0) ∧
    (∀ x, capSmoothCut R d x ∈ Set.Icc (0:ℝ) 1) := by
  have h2 : 0<2*d := by linarith
  refine ⟨?_,?_,?_⟩
  · intro x hx
    apply Real.smoothTransition.one_of_one_le
    apply (le_div_iff₀ h2).mpr
    linarith
  · intro x hx
    apply Real.smoothTransition.zero_of_nonpos
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) h2.le
  · intro x
    exact ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

/-- The physical cap payment is now instantiated with actual smooth
functions, not an existential finite interpolant. R>0 is the licensed
positive original slot radius. The k=0 case is handled separately. -/
theorem eventually_capOriginal_explicitSmooth
    (C k J m A : ℕ) (hC : 1≤C)
    {c a θ M Cρ : ℝ} (hc : 0<c) (ha : 0<a)
    (hθ0 : 0≤θ) (hθ1 : θ<1) (hM : 0≤M) (hCρ : 0≤Cρ)
    (epsilon : ℝ) (hepsilon : 0<epsilon) :
    ∀ᶠ N : ℕ in atTop, ∀ P : ℕ, ∀ Q : Finset ℕ, ∀ rho : ℕ→ℝ,
      ∀ i : Fin k, ∀ R : ℝ, ∀ W : (Fin k→Fin (P+1))→ℝ,
      0<R →
      Q ⊆ Ioc 0 (Nat.floor ((N:ℝ)^θ)) →
      (∀ q∈Q, |rho q|≤Cρ*(q.divisors.card:ℝ)^J) →
      (∀ t, |W t|≤M*(Real.log (N:ℝ))^m) →
      (∀ t∈labelledPrimeTuples k P, W t≠0 →
        (∀ s, c*(N:ℝ)^a≤((t s).val:ℝ)) ∧ labelledProduct t≤C*N) →
      let d := capRelativeWidth A (capPhysicalLogOrder k J m) N * R
      ContDiff ℝ ∞ (capSmoothCut R d) ∧
      |primeProductSignedError k P N Q rho (fun t=>W t*capSharp i R t) -
        primeProductSignedError k P N Q rho
          (fun t=>W t*capSmoothCut R d ((t i).val:ℝ))| ≤
        epsilon*(N:ℝ)/(Real.log (N:ℝ))^A := by
  obtain ⟨_,hψlo,hψhi,_⟩ := capDyadicProfile_properties
  filter_upwards [eventually_capOriginal_physicalScale C k J m A hC
    hc ha hθ0 hθ1 hM hCρ capDyadicProfile hψlo hψhi epsilon hepsilon,
    ImbalancedChen.eventually_one_le_nat_log] with N hpay hlog
  intro P Q rho i R W hR hQ hρ hW hgeom
  dsimp only
  let d := capRelativeWidth A (capPhysicalLogOrder k J m) N * R
  have hd : 0<d := by
    dsimp [d,capRelativeWidth]
    have hlogpos : 0<Real.log (N:ℝ) := by linarith
    positivity
  obtain ⟨hlo,hhi,hχ⟩ := capSmoothCut_properties R d hd
  refine ⟨capSmoothCut_contDiff R d, ?_⟩
  exact hpay P Q rho i R (capSmoothCut R d) W hR.le
    (fun x hx => hlo x hx.le) (fun x hx => hhi x hx.le)
    hχ hQ hρ hW hgeom

#print axioms capDyadicProfile_properties
#print axioms capSmoothCut_contDiff
#print axioms capSmoothCut_properties
#print axioms eventually_capOriginal_explicitSmooth
end
end ImbalancedChen.Part3.F043V4
