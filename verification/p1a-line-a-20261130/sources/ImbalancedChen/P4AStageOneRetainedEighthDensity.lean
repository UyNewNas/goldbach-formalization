import ImbalancedChen.P1Full87OriginalFourthTaggedDensity
import ImbalancedChen.P4AOriginalFull87SourcePrimeTests

/-!
Stage I reduction of the actual eighth-rank integral credit.
Build and dependency evidence are recorded separately.

S1 retains the original physical coefficient and strategy. It counts only
the original radial seed (Cell.remaining .seed, source index 7) and the
fourteen original ascending cells in the eighth-rank integral credit.
This is not the winner9 refinement seed at source index 41.

Frozen numerical-appendix.tex, lines 235-241 and 277-284, treats savings
as nonnegative and compares changes on their own historical parents.
The first theorem below uses the actual source kernel's nonnegativity.
The second instantiates the existing original-fourth tagged supplier,
preserving its parameters, coefficient, pointwise upper bound and support.

No numerical floor for G15 or G16, parent-six bound, K1 endpoint, or S1
terminal is asserted. No G17-G22 numerical floor is assumed.

Pinned existing source: goldbach-formalization@27200a8c91185b37c9de7bf6c8aed46030ab920d.
The later 99ce63914c95eed5e6713c0d19049bcbeb4b84bf change is evidence only.
Use the already validated verification/p1a-line-a-20261130/sources overlay:
  P1Full87OriginalFourthTaggedDensity.lean
    git blob 4cad34f94d7f12d8637cbbc24fd3c353cd6061b7
  P4AOriginalFull87SourcePrimeTests.lean
    git blob 93fe533bc700e8700ec1cf5c112b6bfef399ef71
  P4AOriginalFull87EighthKernelControl.lean
    git blob 9c463af5937bd4c15ea95239d10470de5089b380
Their existing normal/kernel/axiom receipts are under the corresponding
verification/p1a-line-a-20261130/evidence directories. This module requires
its own targeted build, independent kernel replay, and dependency audit.
-/

namespace ImbalancedChen.P4AStageOneRetainedEighthDensity

noncomputable section
open scoped Classical BigOperators
open MeasureTheory
open P1OriginalFourthArchiveWireSource
open P1HistoricalFifthCommonSourceData (sourceData)
open P1Full87ActualTaggedCoefficient (rho)
open P1HistoricalFifthFiniteFallbackPolicy (sigma)
open P4AOriginalFull87HistoryCore (width)
open P4AOriginalFull87SourceDictionary (Cell)
open P4AOriginalFull87SourcePrimeTests (cellIntegral)
open P4AOriginalFull87StrictActionTrim (sourceSet sourceSet_measurable)
open P4AOriginalFull87EighthKernelControl (kernel_bounds)
open P4AOriginalVariableFifthPhysicalLedger (raw)
open P1Full87ActualFiniteEighth (parent6)

attribute [local irreducible] originalFourthLiteral originalFourthWireRows

/-- The fifteen literal retained sources are distinct members of the same
original 87-cell integral sum. All uncounted source integrals are nonnegative. -/
theorem retained_eighth_integrals_le_full87 :
    cellIntegral (.remaining .seed) +
      (∑ i : Fin 14, cellIntegral (.remaining (.ascending i))) ≤
        ∑ c : Cell, cellIntegral c := by
  classical
  have hmass (c : Cell) : 0 ≤ cellIntegral c := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem (sourceSet_measurable c)] with t ht
    exact (kernel_bounds ht).1
  let A : Finset Cell :=
    Finset.univ.image (fun i : Fin 14 => Cell.remaining (.ascending i))
  let S : Finset Cell := insert (Cell.remaining .seed) A
  have hinj : Function.Injective
      (fun i : Fin 14 => Cell.remaining (.ascending i)) := by
    intro i j h
    cases h
    rfl
  have hseed : Cell.remaining .seed ∉ A := by
    simp [A]
  have ha : (∑ c ∈ S, cellIntegral c) =
      cellIntegral (.remaining .seed) +
        ∑ i : Fin 14, cellIntegral (.remaining (.ascending i)) := by
    dsimp only [S]
    rw [Finset.sum_insert hseed]
    exact congrArg (fun x : ℝ => cellIntegral (.remaining .seed) + x)
      (Finset.sum_image (fun i _ j _ h => hinj h))
  rw [← ha]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ S) (fun c _ _ => hmass c)

/-- Reuse the already named actual rho; weaken only the deducted integral
credit. Every other conclusion and the original parameter order are retained. -/
theorem exists_original_fourth_retained_eighth_source_gain
    (nu eta betaMax : ℝ)
    (hnu : 0 < nu) (heta : 0 < eta) (hMax : 0 < betaMax) :
    ∃ r0 : ℕ, ∀ r ≥ r0, ∃ n0 : ℕ, ∀ n ≥ n0,
    ∃ e0 : ℝ, 0 < e0 ∧ ∀ e : ℚ, 0 < (e:ℝ) → (e:ℝ) < e0 →
    ∀ chi : ℝ, 0 < chi → chi < (e:ℝ)/10 →
    ∃ q0 : ℕ, 0 < q0 ∧ ∀ q ≥ q0, ∀ omega : ℝ, omega ≤ 1/100 →
    let d := sourceData originalRows4 originalAdmission4 e q chi omega
    ∃ m : ℕ, 2 ≤ m ∧ ∃ beta : ℝ, 0 < beta ∧ beta < 1/8 ∧ beta < betaMax ∧
      nu*beta < 1/1000 ∧ nu*beta < sigma m/128 ∧
      ∃ tau0 : ℝ, 0 < tau0 ∧ ∃ N0 : ℕ, 2 ≤ N0 ∧
      ∀ N ≥ N0, Even N → ∀ tau : ℝ, 0 < tau → tau ≤ tau0 →
        let w := (N:ℝ)^(nu*beta^2)
        let z := (N:ℝ)^(19/96:ℝ)
        let L := (N:ℝ)^(nu*beta)
        let moduli := P4AUpperTaggedBetaAttachment.support N N w z
        let Rho := rho (width r) n d m N N w z tau L
        1 < w ∧ 1 < L ∧ w ≤ z ∧ w ≤ L ∧ z ≤ (N:ℝ) ∧
        physicalDensitySum moduli Rho * Real.log (N:ℝ) / singularSeries N <
          raw (parent6 d m N false) N N 0 z * Real.log (N:ℝ) / singularSeries N -
            (cellIntegral (.remaining .seed) +
              ∑ i : Fin 14, cellIntegral (.remaining (.ascending i))) + eta ∧
        (∀ k : ℤ, actualSmallRoughIndicator N z k ≤
          physicalDivisorSum moduli Rho k.natAbs) ∧
        (∀ b : ℕ, |Rho b| ≤ 1) ∧
        (∀ b : ℕ, Rho b ≠ 0 →
          Squarefree b ∧ b.Coprime N ∧ (b:ℝ) < (N:ℝ)^(599/1000:ℝ)) := by
  have hretained := retained_eighth_integrals_le_full87
  obtain ⟨r0, Hr⟩ :=
    P1Full87OriginalFourthTaggedDensity.exists_original_fourth_tagged_source_gain
      nu eta betaMax hnu heta hMax
  refine ⟨r0, ?_⟩
  intro r hr
  obtain ⟨n0, Hn⟩ := Hr r hr
  refine ⟨n0, ?_⟩
  intro n hn
  obtain ⟨e0, he0, He⟩ := Hn n hn
  refine ⟨e0, he0, ?_⟩
  intro e he hee chi hchi hchie
  obtain ⟨q0, hq0, Hq⟩ := He e he hee chi hchi hchie
  refine ⟨q0, hq0, ?_⟩
  intro q hq omega homega
  obtain ⟨m, hm, beta, hbeta, hbeta8, hbetaMax, hsmall, hsigma,
    tau0, htau0, N0, hN0, Hfamily⟩ := Hq q hq omega homega
  refine ⟨m, hm, beta, hbeta, hbeta8, hbetaMax, hsmall, hsigma,
    tau0, htau0, N0, hN0, ?_⟩
  intro N hN hEven tau ht htau
  obtain ⟨hwN, hL, hwz, hwL, hzN, hgain, hmajorant, hbound, hsupport⟩ :=
    Hfamily N hN hEven tau ht htau
  refine ⟨hwN, hL, hwz, hwL, hzN, ?_, hmajorant, hbound, hsupport⟩
  linarith only [hgain, hretained]

end
end ImbalancedChen.P4AStageOneRetainedEighthDensity

#print axioms ImbalancedChen.P4AStageOneRetainedEighthDensity.retained_eighth_integrals_le_full87
#print axioms ImbalancedChen.P4AStageOneRetainedEighthDensity.exists_original_fourth_retained_eighth_source_gain

