import ImbalancedChen.P3BActualRawBand5978
import UpperFullProjectionApplicationCheck

namespace ImbalancedChen.P3BActualTaggedSmoothRemainder
noncomputable section
open Classical Filter Finset Part3 P4B
open scoped BigOperators Topology List
open P3BActualMediumFamily P3BActualTwoLongBand5978
open P3BActualTaggedRankTwo P3BActualTaggedHighRank P3BActualTaggedGroupTensor
open P3BActualTaggedRegularMedium P3BActualTaggedRegularSum P3BActualTaggedUnitSlots
open P4AUpperTaggedParityCompiler
open P5Z.ActualCompactWeightedSlots P5Z.ActualComputedWLocalScale

/-- Only the proven raw slice is removed; other rows and L<=1 stay unchanged. -/
def paidRawBand5978 {K : ℕ} {b trim width ζ : ℝ} (D : ℕ)
    (s : Row K b trim width ζ) (cap : ℕ) (w z tau L : ℝ)
    (keep : List ℕ → Bool) : Finset ℕ :=
  if band5978Eligible s.N s.order s.pair ∧ 0 < tau ∧ 1 < L then
    (rawSupport keep s.N cap w z).filter fun q =>
      D < q ∧ (s.N:ℝ)^(5977/10000:ℝ) < (q:ℝ) ∧
      q ≤ ⌊(s.N:ℝ)^(5978/10000:ℝ)⌋₊ ∧
      ∃ xs : List ℕ, xs <+ roughPrimeUniverse s.N cap w z ∧
        Even xs.length ∧ 3 ≤ xs.length ∧ xs.prod = q
  else ∅

def modeHighRawBandComplement {K : ℕ} {b trim width ζ : ℝ} (D : ℕ)
    (s : Row K b trim width ζ) (cap : ℕ) (w z tau L : ℝ)
    (keep : List ℕ → Bool) (tag : ℕ → List Bool) : ℂ :=
  modeHighRawBandSlice D s cap w z tau L keep tag
    (P4AUpperTaggedBetaAttachment.support s.N cap w z \
      paidRawBand5978 D s cap w z tau L keep)

private theorem modeHighRawBand_exact_split {K : ℕ} {b trim width ζ : ℝ} (D : ℕ)
    (s : Row K b trim width ζ) (cap : ℕ) (w z tau L : ℝ)
    (keep : List ℕ → Bool) (tag : ℕ → List Bool) :
    modeHighRemainderAbove 0 D s cap w z tau L keep tag =
      modeHighRawBandSlice D s cap w z tau L keep tag
        (paidRawBand5978 D s cap w z tau L keep) +
      modeHighRawBandComplement D s cap w z tau L keep tag := by
  unfold modeHighRawBandComplement modeHighRawBandSlice modeHighRemainderAbove highCellErrorAbove
  rw [← mul_add, ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro owner ho
  dsimp only
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro key hk
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro a ha
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro q hq
  have hmem : a*q ∈ P4AUpperTaggedBetaAttachment.support s.N cap w z :=
    mem_image.mpr ⟨(a,q),mem_product.mpr ⟨ha,(mem_filter.mp hq).1⟩,rfl⟩
  by_cases h : a*q ∈ paidRawBand5978 D s cap w z tau L keep
  · simp [h,hmem]
  · simp [h,hmem]

theorem eventually_fullProjection_le_rawBandComplement
    (K A : ℕ) (hK : 2 ≤ K) {b trim width ζ κ alpha a : ℝ}
    (hb : 0 < b) (hwidth : 0 < width) (hζ : 0 < ζ) (hκ : 0 < κ)
    (hmove : 1/(1+κ) < 1-trim-width)
    (hshort : 18*ζ < a) (hgapExponent : a < alpha)
    (hgap : 2*width ≤ P4BOuterRampRoughness.baseline b trim-alpha) :
    ∀ᶠ N : ℕ in atTop, ∀ (s : Row K b trim width ζ), s.N = N →
      ∀ (D cap : ℕ) (w tau L : ℝ) (keep : List ℕ → Bool) (tag : ℕ → List Bool),
        ‖modeHighRemainderAbove 0 D s cap w ((N:ℝ)^(19/96:ℝ)) tau L keep tag‖ ≤
          (N:ℝ)/Real.log (N:ℝ)^A +
          ‖modeHighRawBandComplement D s cap w ((N:ℝ)^(19/96:ℝ)) tau L keep tag‖ := by
  filter_upwards [eventually_modeHighRawBandSlice_logAccuracy K A hK hb hwidth hζ hκ hmove hshort hgapExponent hgap,
    eventually_ge_atTop (2:ℕ)] with N hBand hN
  intro s hs D cap w tau L keep tag
  let z := (N:ℝ)^(19/96:ℝ)
  let Q := paidRawBand5978 D s cap w z tau L keep
  have hPay : ‖modeHighRawBandSlice D s cap w z tau L keep tag Q‖ ≤
      (N:ℝ)/Real.log (N:ℝ)^A := by
    by_cases h : band5978Eligible N s.order s.pair ∧ 0 < tau ∧ 1 < L
    · apply hBand s hs h.1 D cap w tau L h.2.1 h.2.2 keep tag Q
      intro q hq
      have hh : band5978Eligible s.N s.order s.pair ∧ 0 < tau ∧ 1 < L := by simpa only [hs] using h
      have hm := mem_filter.mp (show q ∈ (rawSupport keep s.N cap w z).filter _ by
        simpa only [Q,paidRawBand5978,if_pos hh] using hq)
      obtain ⟨hraw,hD,hlo,hhi,hxs⟩ := hm
      exact ⟨hD,by simpa only [hs] using hlo,by simpa only [hs] using hhi,
        by simpa only [hs] using hraw,by simpa only [hs] using hxs⟩
    · have hh : ¬ (band5978Eligible s.N s.order s.pair ∧ 0 < tau ∧ 1 < L) := by simpa only [hs] using h
      have hzero : Q = ∅ := by simp [Q,paidRawBand5978,hh]
      rw [hzero]
      simp [modeHighRawBandSlice]
      positivity
  rw [modeHighRawBand_exact_split]
  exact (norm_add_le _ _).trans (add_le_add_right hPay _)

end
end ImbalancedChen.P3BActualTaggedSmoothRemainder

namespace ImbalancedChen.P3BWallPaidTerminal

noncomputable section
open Classical Finset Filter MeasureTheory Part3 P4B P4BOuterRampRoughness
open P3BUpperWallTerminal P3BSmoothOuter P3BSmoothOuterMass
open P3BUpperShellPaid P3BThreeStripReduction
open P3BActualMediumFamily P3BActualMediumSlot P3BActualSmoothBlockOrders
open P3BActualBrunEligibleRetainedModes P3BActualOneBrunRetainedModes
open P3BActualAttachedCoarseCap Part3.M001.F041Drappeau20261203
open P4AUpperTaggedParityCompiler P3BActualTaggedRankTwo
open P3BActualTaggedSmoothRemainder
open scoped BigOperators Topology



theorem checked_original_upper_from_raw_band_complement
    (K : ℕ) (hK : 2 ≤ K) {densityConstant b trim ζ κ : ℝ}
    (hDensityConstant : 0 < densityConstant) (hb : 0 < b) (hb1 : b < 1)
    (htrim : 0 < trim) (hζ : 0 < ζ) (hζmax : ζ ≤ 1/1000)
    (hκ : 0 < κ) (hκmax : κ ≤ (ζ/2000)/200)
    (htrimReserve : trim < κ / (4*(1+κ)))
    (hbelow : (19/96 : ℝ) < baseline b trim)
    (ω ell tau e : ℝ → ℝ) (m : ℝ → ℕ)
    (hω : ∀ delta : ℝ, 0 < delta → 0 < ω delta)
    (hωmax : ∀ delta : ℝ, 0 < delta → ω delta ≤ 19/96)
    (hEll : ∀ delta : ℝ, 0 < delta → 0 ≤ ell delta)
    (hell : ∀ delta : ℝ, 0 < delta → ell delta ≤ 1/1000)
    (ht : ∀ delta : ℝ, 0 < delta → 0 < tau delta)
    (he : ∀ delta : ℝ, 0 < delta → 0 ≤ e delta)
    (keep : ℝ → ℕ → List ℕ → Bool) (tag : ℝ → ℕ → ℕ → List Bool)
    (htag : ∀ delta : ℝ, 0 < delta → ∀ N : ℕ, 2 ≤ N →
      preservesFirst N N ((N:ℝ)^(ω delta)) ((N:ℝ)^thirdPrefixRho)
        (keep delta N) (tag delta N))
    (hfirst : ∀ delta : ℝ, 0 < delta → ∀ N : ℕ, 2 ≤ N →
      ∀ p ∈ roughPrimeUniverse N N ((N:ℝ)^(ω delta)) ((N:ℝ)^thirdPrefixRho),
        keep delta N [p] = true ↔ historicalFirstTests (e delta) (m delta) N p)
    (J : ℕ) (hJ : 2 ≤ J)
    {M H E : ℕ+ → Type} [∀ z, Countable (M z)] [∀ z, Countable (H z)]
    [∀ z, MeasurableSpace (M z)] [∀ z, MeasurableSingletonClass (M z)]
    [∀ z, MeasurableSpace (H z)] [∀ z, MeasurableSingletonClass (H z)]
    [∀ z, Fintype (E z)]
    (t : ∀ z, M z → ℝ) (khol : ∀ z, H z → ℕ)
    (RM : ∀ z, Bool → M z → ℤ → ℂ) (RH : ∀ z, Bool → H z → ℕ → ℂ)
    (lambda : ∀ z, E z → ℝ) (RE : ∀ z, Bool → E z → ℤ → ℂ)
    (inputs : ClassicalInputs M H E t khol RM RH lambda RE J
      (min (1/4 : ℝ) ((((ζ/2000)/280)/8)/(44*(κ+120)))))
    (hMajor : ∀ delta : ℝ, 0 < delta → ∀ᶠ N : ℕ in atTop, Even N →
      let w := (N:ℝ)^(ω delta)
      let z := (N:ℝ)^(19/96:ℝ)
      let L := (N:ℝ)^(ell delta)
      let Q := P4AUpperTaggedBetaAttachment.support N N w z
      let rho := P4AUpperTaggedBetaAttachment.rho
        (keep delta N) (tag delta N) N N w z (tau delta) L
      ∀ n : ℕ,
        (if Nat.Coprime n (sieveProduct N (Nat.ceil z)) then (1:ℝ) else 0) ≤
          physicalDivisorSum Q rho n)
    (hDensity : ∀ delta : ℝ, 0 < delta → ∀ᶠ N : ℕ in atTop, Even N →
      let w := (N:ℝ)^(ω delta)
      let z := (N:ℝ)^(19/96:ℝ)
      let L := (N:ℝ)^(ell delta)
      let Q := P4AUpperTaggedBetaAttachment.support N N w z
      let rho := P4AUpperTaggedBetaAttachment.rho
        (keep delta N) (tag delta N) N N w z (tau delta) L
      physicalDensitySum Q rho ≤
        (densityConstant + delta) * (singularSeries N / Real.log (N:ℝ)))
    (hCap : ∀ delta : ℝ, 0 < delta → ∀ᶠ N : ℕ in atTop, Even N →
      let w := (N:ℝ)^(ω delta)
      let z := (N:ℝ)^(19/96:ℝ)
      let L := (N:ℝ)^(ell delta)
      let Q := P4AUpperTaggedBetaAttachment.support N N w z
      let rho := P4AUpperTaggedBetaAttachment.rho
        (keep delta N) (tag delta N) N N w z (tau delta) L
      ∀ q ∈ Q, rho q ≠ 0 → (q:ℝ) ≤ (N:ℝ)^(3/5:ℝ))
    (hTail : ∀ delta widthMax : ℝ, 0 < delta → 0 < widthMax →
      ∃ width : ℝ, 0 < width ∧ width ≤ widthMax ∧
        ∃ CA : ℝ, 0 ≤ CA ∧ ∀ᶠ N : ℕ in atTop, Even N →
          ∀ s : Row K b trim width ζ, s.N = N →
            ¬ (wideBrunEligible N s.order s.pair ∨ oneBrunEligible N s.order s.pair) →
            ‖modeHighRawBandComplement
              (max ⌊(N:ℝ)^(191/384:ℝ)⌋₊
                ⌊Real.sqrt (N:ℝ)/Real.log (N:ℝ)^(2097177:ℕ)⌋₊) s N
              ((N:ℝ)^(ω delta)) ((N:ℝ)^(19/96:ℝ)) (tau delta)
              ((N:ℝ)^(ell delta)) (keep delta N) (tag delta N)‖ ≤
                CA * (N:ℝ) / Real.log (N:ℝ)^(17:ℕ)) :
    ∀ tolerance : ℝ, 0 < tolerance → ∀ᶠ N : ℕ in atTop, Even N →
      (RealB b N : ℝ) ≤
        (densityConstant * Real.log (1 / b) + tolerance) * singularNormalization N
 := by
  apply checked_original_upper_from_full_projection_tail
    K hK hDensityConstant hb hb1 htrim hζ hζmax hκ hκmax htrimReserve hbelow
    ω ell tau e m hω hωmax hEll hell ht he keep tag htag hfirst
    J hJ t khol RM RH lambda RE inputs hMajor hDensity hCap
  intro delta widthMax hdelta hWidthMax
  let reserveGap := κ / (4*(1+κ)) - trim
  let geoGap := baseline b trim - (19/100:ℝ)
  let ceiling := min widthMax (min (reserveGap/2) (geoGap/2))
  have hReserveGap : 0 < reserveGap := sub_pos.mpr htrimReserve
  have hGeoGap : 0 < geoGap := by dsimp [geoGap]; linarith
  have hCeiling : 0 < ceiling := lt_min hWidthMax
    (lt_min (by positivity) (by positivity))
  obtain ⟨width,hwidth,hWidthCeiling,CA,hCA,hTailN⟩ := hTail delta ceiling hdelta hCeiling
  have hWidthMax' : width ≤ widthMax := hWidthCeiling.trans (min_le_left _ _)
  have hWidthReserve : width ≤ reserveGap/2 :=
    hWidthCeiling.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hWidthGeo : width ≤ geoGap/2 :=
    hWidthCeiling.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hreserve : trim + width < κ / (4*(1+κ)) := by
    dsimp only [reserveGap] at hWidthReserve hReserveGap
    linarith only [hWidthReserve,hReserveGap]
  have hMove : 1/(1+κ) < 1-trim-width := by
    have hh : 0 < 1+κ := by linarith only [hκ]
    apply (div_lt_iff₀ hh).mpr
    have h := (lt_div_iff₀ (show 0 < 4*(1+κ) by positivity)).mp hreserve
    nlinarith only [h,hκ]
  have hGeom : 2*width ≤ baseline b trim-(19/100:ℝ) := by
    dsimp only [geoGap] at hWidthGeo
    linarith
  have hPay := eventually_fullProjection_le_rawBandComplement K 17 hK
    hb hwidth hζ hκ hMove (a := (1/10:ℝ)) (alpha := (19/100:ℝ))
    (by linarith) (by norm_num) hGeom
  refine ⟨width,hwidth,hWidthMax',CA+1,by linarith,?_⟩
  filter_upwards [hPay,hTailN] with N hPayN hTailN
  intro hEven s hs hn
  have hRest := hTailN hEven s hs hn
  exact (hPayN s hs _ N ((N:ℝ)^(ω delta)) (tau delta) ((N:ℝ)^(ell delta))
    (keep delta N) (tag delta N)).trans (by
      calc
        (N:ℝ)/Real.log (N:ℝ)^17 + _ ≤ (N:ℝ)/Real.log (N:ℝ)^17 + CA*(N:ℝ)/Real.log (N:ℝ)^17 :=
          add_le_add_left hRest _
        _ = _ := by ring)

end
end ImbalancedChen.P3BWallPaidTerminal

#print axioms ImbalancedChen.P3BActualTaggedSmoothRemainder.eventually_fullProjection_le_rawBandComplement
#print axioms ImbalancedChen.P3BWallPaidTerminal.checked_original_upper_from_raw_band_complement
