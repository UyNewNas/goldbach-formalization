import ImbalancedChen.P3BActualTaggedHighConductorSubhalf
import ImbalancedChen.P3BActualTaggedHighConductorAbove
import ImbalancedChen.P3BActualTaggedHighConductorRemainder
import Batteries.Tactic.OpenPrivate

/-! Uniform payment of the below-half physical-modulus part of the same
high-conductor remainder, followed by the original smooth PP consumer. -/
namespace ImbalancedChen.P3BActualTaggedSmoothRemainder

noncomputable section
open Classical Finset Filter MeasureTheory Part3 P4B
open scoped BigOperators Topology
open P3BActualMediumFamily P3BActualMediumSlot P3BActualSmoothBlockOrders
open P3BActualBrunEligibleRetainedModes P3BActualOneBrunRetainedModes
open P3BActualAttachedCoarseCap Part3.M001.F041Drappeau20261203
open P4AUpperTaggedParityCompiler P3BActualTaggedRankTwo
open P5Z.ActualComputedWLocalScale (modeScalar_norm_le_log_sq)
open private low_mode_budget_cancel from ImbalancedChen.P3BActualTaggedLowConductorUniform
open private conductor_log_budget from ImbalancedChen.P3BActualTaggedHighConductorRemainder

/-- Pay physical moduli at most N^(191/384) in the actual high-conductor
owner remainder. The owner estimate is requested at P+2 before paying
the original mode scalar and the original owner bank. -/
theorem eventually_modeHighRemainder_sub_above_logAccuracy
    (P K : ℕ) (hK : 2 ≤ K) {b trim width ζ κ : ℝ}
    (hwidth : 0 < width) (hζ : 0 < ζ) (hζmax : ζ ≤ 1/1000)
    (hκ : 0 < κ) (hgap : 1/(1+κ) < 1-trim-width) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (s : Row K b trim width ζ), s.N = N →
      ∀ (cap : ℕ) (w z tau L : ℝ) (keep : List ℕ → Bool) (tag : ℕ → List Bool),
        ‖modeHighRemainder ⌊Real.log (N:ℝ)^(subhalfConductorExponent (P+2))⌋₊
            s cap w z tau L keep tag -
          modeHighRemainderAbove ⌊Real.log (N:ℝ)^(subhalfConductorExponent (P+2))⌋₊
            ⌊(N:ℝ)^(191/384:ℝ)⌋₊ s cap w z tau L keep tag‖ ≤
          D*(N:ℝ)/Real.log (N:ℝ)^P := by
  obtain ⟨C,hC,hOwner⟩ := eventually_owner_highSubhalf_logAccuracy
    (P+2) K hK (b := b) hwidth hζ hζmax hκ hgap
  refine ⟨36*13*C, by positivity, ?_⟩
  filter_upwards [hOwner, eventually_ge_atTop (2:ℕ), eventually_one_le_nat_log]
    with N hOwner hN hl1
  intro s hs cap w z tau L keep tag
  let l := Real.log (N:ℝ)
  let R := ⌊l^(subhalfConductorExponent (P+2))⌋₊
  let Q := ⌊(N:ℝ)^(191/384:ℝ)⌋₊
  have hl : 0 < l := zero_lt_one.trans_le hl1
  have hsum :
      (∑ owner ∈ s.ownerBank,
        ∑ q ∈ Icc 1 Q, ‖highDiscrepancy R N (s.ownerAtom owner) q‖) ≤
          13*(C*N/l^(P+2)) := by
    calc
      _ ≤ ∑ owner ∈ s.ownerBank, C*N/l^(P+2) :=
        sum_le_sum fun owner ho => hOwner s hs owner ho
      _ = (s.ownerBank.card:ℝ)*(C*N/l^(P+2)) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by exact_mod_cast s.ownerBank_card) (by positivity)
  have hsc := modeScalar_norm_le_log_sq s (hs.symm ▸ hN) (hs.symm ▸ hl1)
  rw [hs] at hsc
  have hPool := modeHighRemainder_sub_above_le_pool R Q s cap w z tau L keep tag
  rw [hs] at hPool
  calc
    _ ≤ ‖s.modeScalar‖ * ∑ owner ∈ s.ownerBank,
        ∑ q ∈ Icc 1 Q, ‖highDiscrepancy R N (s.ownerAtom owner) q‖ := hPool
    _ ≤ ‖s.modeScalar‖ * (13*(C*N/l^(P+2))) :=
      mul_le_mul_of_nonneg_left hsum (norm_nonneg _)
    _ ≤ (36*l^2)*(13*(C*N/l^(P+2))) :=
      mul_le_mul_of_nonneg_right hsc (by positivity)
    _ = _ := low_mode_budget_cancel C (N:ℝ) l P hl.ne'

/-- The original smooth PP estimate after paying the below-half physical
moduli in its high-conductor remainder. The only remaining mode premise
is the same owner sum on physical moduli strictly above N^(191/384).
All original classical inputs, strategy assumptions and non-Brun scope remain. -/
theorem eventually_tagged_smooth_error_le_high_conductor_above_remainder
    (P K : ℕ) (hK : 2 ≤ K) {b trim width ζ κ alpha a ω ell : ℝ}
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
        ‖modeHighRemainderAbove
          ⌊Real.log (N:ℝ)^(subhalfConductorExponent (P+16))⌋₊
          ⌊(N:ℝ)^(191/384:ℝ)⌋₊ s (cap N) w z tau L (keep N) (tag N)‖ ≤ R) →
      |primeProductSignedError 2 N N Q ρ
        (smoothPhysicalPairOuterRamp b N (manuscriptHalfProductCutoff trim N) width)| ≤
          D * (N:ℝ) / Real.log N^P + C * Real.log N^14 * R := by
  have hMove : 1/(1+κ) < 1-trim-width := by
    have hh : 0 < 1+κ := by linarith only [hκ]
    apply (div_lt_iff₀ hh).mpr
    have h := (lt_div_iff₀ (show 0 < 4*(1+κ) by positivity)).mp hreserve
    nlinarith only [h,hκ]
  let B := subhalfConductorExponent (P+16)
  obtain ⟨DH,hDH,hHigh⟩ := eventually_modeHighRemainder_sub_above_logAccuracy
    (P+14) K hK (b := b) hwidth hζ hζmax hκ hMove
  simp only [Nat.add_assoc] at hHigh
  obtain ⟨D,C,hD,hC,hOrig⟩ := eventually_tagged_smooth_error_le_high_conductor_remainder
    P B K hK hb hwidth hζ hζmax hκ hκmax hreserve hshort hgapExponent hgap
    hω hEll hell cap ht keep tag htag he hfirst J hJ t khol RM RH lambda RE inputs
  refine ⟨D+C*DH,C,lt_of_lt_of_le hD
    (le_add_of_nonneg_right (mul_nonneg hC hDH.le)),hC,?_⟩
  filter_upwards [hOrig,hHigh,eventually_one_le_nat_log] with N hOrig hHigh hl1
  intro w z L Q ρ hCap R hR hRest
  let l := Real.log (N:ℝ)
  let EH := DH*(N:ℝ)/l^(P+14)
  let cutoff := ⌊(N:ℝ)^(191/384:ℝ)⌋₊
  have hl : 0 < l := zero_lt_one.trans_le hl1
  have hEH : 0 ≤ EH := div_nonneg (mul_nonneg hDH.le (Nat.cast_nonneg _))
    (pow_nonneg hl.le _)
  have hRem : ∀ s : Row K b trim width ζ, s.N = N →
      ¬ (wideBrunEligible N s.order s.pair ∨ oneBrunEligible N s.order s.pair) →
      ‖modeHighRemainder ⌊l^B⌋₊ s (cap N) w z tau L (keep N) (tag N)‖ ≤ EH+R := by
    intro s hs hn
    have hHighS := hHigh s hs (cap N) w z tau L (keep N) (tag N)
    have htri := norm_add_le
      (modeHighRemainder ⌊l^B⌋₊ s (cap N) w z tau L (keep N) (tag N) -
        modeHighRemainderAbove ⌊l^B⌋₊ cutoff s (cap N) w z tau L (keep N) (tag N))
      (modeHighRemainderAbove ⌊l^B⌋₊ cutoff s (cap N) w z tau L (keep N) (tag N))
    rw [sub_add_cancel] at htri
    exact htri.trans (add_le_add hHighS (hRest s hs hn))
  calc
    _ ≤ D*(N:ℝ)/l^P + C*l^14*(EH+R) :=
      hOrig hCap (EH+R) (add_nonneg hEH hR) hRem
    _ = _ := conductor_log_budget D C DH (N:ℝ) R l P hl.ne'

end
end ImbalancedChen.P3BActualTaggedSmoothRemainder
