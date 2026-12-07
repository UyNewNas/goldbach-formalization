import ImbalancedChen.P3BActualTaggedLowConductorUniform
import ImbalancedChen.P3BActualTaggedConductorSplit

/-! The frozen signed PP consumer after paying its actual small-conductor
part. The only remaining mode premise is the explicit high-conductor sum. -/
namespace ImbalancedChen.P3BActualTaggedSmoothRemainder

noncomputable section
open Classical Finset Filter MeasureTheory Part3 P4B
open scoped BigOperators Topology
open P3BActualMediumFamily P3BActualMediumSlot P3BActualSmoothBlockOrders
open P3BActualBrunEligibleRetainedModes P3BActualOneBrunRetainedModes
open P3BActualAttachedCoarseCap Part3.M001.F041Drappeau20261203
open P4AUpperTaggedParityCompiler
open P3BActualTaggedRankTwo

private theorem conductor_log_budget (D C DL N R l : ℝ) (P : ℕ) (hl : l ≠ 0) :
    D*N/l^P + C*l^14*(DL*N/l^(P+14)+R) =
      (D+C*DL)*N/l^P + C*l^14*R := by
  rw [pow_add]
  field_simp [hl]
  ring

/-- The original F043 smooth outer estimate with the same physical Q/rho,
classical inputs, owner bank and non-Brun scope. Low conductors are paid
at P+14, including the original outer aggregation loss. -/
theorem eventually_tagged_smooth_error_le_high_conductor_remainder
    (P B K : ℕ) (hK : 2 ≤ K) {b trim width ζ κ alpha a ω ell : ℝ}
    (hb : 0 < b) (hwidth : 0 < width) (hζ : 0 < ζ) (hζmax : ζ ≤ 1/1000)
    (hκ : 0 < κ) (hκmax : κ ≤ (ζ/2000)/200)
    (hreserve : trim + width < κ / (4*(1+κ)))
    (hshort : 18*ζ < a) (hgapExponent : a < alpha)
    (hgap : 2*width ≤ P4BOuterRampRoughness.baseline b trim - alpha)
    (hω : 0 < ω) (hEll : 0 ≤ ell) (hell : ell ≤ 1/1000)
    (cap : ℕ → ℕ) {tau : ℝ} (ht : 0 < tau)
    (keep : ℕ → List ℕ → Bool) (tag : ℕ → ℕ → List Bool)
    (htag : ∀ N : ℕ, 2 ≤ N →
      preservesFirst N (cap N) ((N:ℝ)^ω) ((N:ℝ)^thirdPrefixRho) (keep N) (tag N))
    {e : ℝ} {m : ℕ} (he : 0 ≤ e)
    (hfirst : ∀ N : ℕ, 2 ≤ N →
      ∀ p ∈ roughPrimeUniverse N (cap N) ((N:ℝ)^ω) ((N:ℝ)^thirdPrefixRho),
      keep N [p] = true ↔ historicalFirstTests e m N p)
    (J : ℕ) (hJ : 2 ≤ J)
    {M H E : ℕ+ → Type} [∀ z, Countable (M z)] [∀ z, Countable (H z)]
    [∀ z, MeasurableSpace (M z)] [∀ z, MeasurableSingletonClass (M z)]
    [∀ z, MeasurableSpace (H z)] [∀ z, MeasurableSingletonClass (H z)]
    [∀ z, Fintype (E z)]
    (t : ∀ z, M z → ℝ) (khol : ∀ z, H z → ℕ)
    (RM : ∀ z, Bool → M z → ℤ → ℂ) (RH : ∀ z, Bool → H z → ℕ → ℂ)
    (lambda : ∀ z, E z → ℝ) (RE : ∀ z, Bool → E z → ℤ → ℂ)
    (inputs : ClassicalInputs M H E t khol RM RH lambda RE J
      (min (1/4 : ℝ) ((((ζ/2000)/280)/8)/(44*(κ+120))))) :
    ∃ D C : ℝ, 0 < D ∧ 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      let w := (N:ℝ)^ω
      let z := (N:ℝ)^(19/96:ℝ)
      let L := (N:ℝ)^ell
      let Q := P4AUpperTaggedBetaAttachment.support N (cap N) w z
      let ρ := P4AUpperTaggedBetaAttachment.rho (keep N) (tag N) N (cap N) w z tau L
      (∀ q ∈ Q, ρ q ≠ 0 → (q:ℝ) ≤ (N:ℝ)^(3/5:ℝ)) →
      ∀ R : ℝ, 0 ≤ R →
      (∀ s : Row K b trim width ζ, s.N = N →
        ¬ (wideBrunEligible N s.order s.pair ∨ oneBrunEligible N s.order s.pair) →
        ‖modeHighRemainder ⌊Real.log (N:ℝ)^B⌋₊ s (cap N) w z tau L (keep N) (tag N)‖ ≤ R) →
      |primeProductSignedError 2 N N Q ρ
        (smoothPhysicalPairOuterRamp b N (manuscriptHalfProductCutoff trim N) width)| ≤
          D * (N:ℝ) / Real.log N^P + C * Real.log N^14 * R := by
  have hMove : 1/(1+κ) < 1-trim-width := by
    have hh : 0 < 1+κ := by linarith only [hκ]
    apply (div_lt_iff₀ hh).mpr
    have h := (lt_div_iff₀ (show 0 < 4*(1+κ) by positivity)).mp hreserve
    nlinarith only [h,hκ]
  obtain ⟨DL,hDL,hLow⟩ := eventually_modeLowRemainder_logAccuracy
    (P+14) B K hK (b := b) hwidth hζ hκ hMove
  obtain ⟨D,C,hD,hC,hOrig⟩ := eventually_tagged_smooth_error_le_one_or_wide_two_brun_remainder
    P K hK hb hwidth hζ hζmax hκ hκmax hreserve hshort hgapExponent hgap
    hω hEll hell cap ht keep tag htag he hfirst J hJ t khol RM RH lambda RE inputs
  refine ⟨D+C*DL,C,lt_of_lt_of_le hD (le_add_of_nonneg_right (mul_nonneg hC hDL.le)),hC,?_⟩
  filter_upwards [hOrig,hLow,eventually_one_le_nat_log] with N hOrig hLow hl1
  intro w z L Q ρ hCap R hR hRest
  let l := Real.log (N:ℝ)
  let EL := DL*(N:ℝ)/l^(P+14)
  have hl : 0 < l := zero_lt_one.trans_le hl1
  have hEL : 0 ≤ EL := div_nonneg (mul_nonneg hDL.le (Nat.cast_nonneg _))
    (pow_nonneg hl.le _)
  have hRem : ∀ s : Row K b trim width ζ, s.N = N →
      ¬ (wideBrunEligible N s.order s.pair ∨ oneBrunEligible N s.order s.pair) →
      ‖modeRemainder s (cap N) w z tau L (keep N) (tag N)‖ ≤ EL+R := by
    intro s hs hn
    have hLowS := hLow s hs (cap N) w z tau L (keep N) (tag N) hCap
    rw [modeRemainder_eq_low_add_high ⌊l^B⌋₊ s (cap N) w z tau L (keep N) (tag N)]
    exact (norm_add_le _ _).trans (add_le_add hLowS (hRest s hs hn))
  calc
    _ ≤ D*(N:ℝ)/l^P + C*l^14*(EL+R) :=
      hOrig hCap (EL+R) (add_nonneg hEL hR) hRem
    _ = _ := conductor_log_budget D C DL (N:ℝ) R l P hl.ne'

end
end ImbalancedChen.P3BActualTaggedSmoothRemainder
