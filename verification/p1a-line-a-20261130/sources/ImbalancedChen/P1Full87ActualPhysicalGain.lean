import ImbalancedChen.P1Full87ActualIntegralGain
import ImbalancedChen.ActualFirstExitDensityProjection

/-!
SOURCE_ONLY / UNCOMPILED. Do not add this module to the verified manifest
before a focused compile and independent kernel replay.

F030 -> F032: apply the existing one-policy positive presieve projection to
the exact actual finite eighth policy whose ordinary gain has been verified.
The reserve is paid once against the complete final policy, NOT separately
against signed differences or individual source cells.
-/
namespace ImbalancedChen.P1Full87ActualPhysicalGain
noncomputable section
open scoped Classical BigOperators
open VariableEnvelope
open P5OriginalCommonRefinedConstructor (OriginalData)
open P4AOriginalFull87SourceDictionary (Cell)
open P4AOriginalFull87SourcePrimeTests (cellIntegral)
open P4AOriginalFull87HistoryCore (width)
open P1Full87ActualFiniteEighth (parent6 policy)
open P4AOriginalVariableFifthPhysicalLedger (raw physical)

/-- The actual eighth policy with a positive beta presieve earns the
whole original Full87 integral, up to any prescribed combined error.
The choice of beta precedes every trim, mesh, actual data and N.
The ordinary and attachment reserves are separate half-budgets.
This is not the final physical coefficient factorization or All22 bound. -/
theorem exists_positive_presieve_source_gain (nu eps betaMax : ℝ)
    (hnu : 0 < nu) (heps : 0 < eps) (hMax : 0 < betaMax) :
    ∃ beta : ℝ, 0 < beta ∧ beta < 1 / 8 ∧ beta < betaMax ∧
      beta ^ 2 ≤ (19/96 : ℝ)/nu ∧
    ∃ r0 : ℕ, ∀ r ≥ r0, ∃ n0 : ℕ, ∀ n ≥ n0,
    ∃ e0 : ℝ, 0 < e0 ∧ ∀ e : ℚ, 0 < (e:ℝ) → (e:ℝ) < e0 →
    ∀ chi : ℝ, 0 < chi → chi ≤ (e:ℝ)/10 →
    ∃ m0 : ℕ, ∃ N0 : ℕ, 2 ≤ N0 ∧
    ∀ d : OriginalData, d.e = e → d.chi = chi →
      m0 ≤ d.m → d.omega ≤ 1/100 →
    ∀ m N : ℕ, N0 ≤ N → Even N → ∀ f : Bool,
    ∀ cap : ℕ, (N:ℝ)^(19/96:ℝ) ≤ (cap:ℝ) →
      let w := (N:ℝ)^(nu * beta^2)
      let z := (N:ℝ)^(19/96:ℝ)
      let L := (N:ℝ)^(nu * beta)
      1 < w ∧ w ≤ z ∧
      physical (policy (width r) n d m N f) N cap w z L *
        Real.log (N:ℝ) / singularSeries N <
      raw (parent6 d m N f) N cap 0 z * Real.log (N:ℝ) / singularSeries N -
        (∑ c : Cell, cellIntegral c) + eps := by
  have hnr : nu * ((19/96 : ℝ)/nu) = (19/96 : ℝ) := by
    field_simp [hnu.ne'] <;> ring
  obtain ⟨beta,hb,hb8,hbMax,hbr,Nb,hNb,hbeta⟩ :=
    exists_actualSmallRoughRho_density_le_full_reserve nu ((19/96 : ℝ)/nu)
      (eps/2) betaMax hnu (div_pos (by norm_num) hnu) (half_pos heps) hMax
  obtain ⟨r0,hr0⟩ :=
    P1Full87ActualIntegralGain.exists_ordinary_source_gain (eps/2) (half_pos heps)
  refine ⟨beta,hb,hb8,hbMax,hbr,r0,?_⟩
  intro r hr
  obtain ⟨n0,hn0⟩ := hr0 r hr
  refine ⟨n0,?_⟩
  intro n hn
  obtain ⟨e0,he0,h⟩ := hn0 n hn
  refine ⟨e0,he0,?_⟩
  intro e he hee chi hchi hchie
  obtain ⟨m0,Na,hNa,ha⟩ := h e he hee chi hchi hchie
  refine ⟨m0,max Na Nb,hNa.trans (le_max_left _ _),?_⟩
  intro d hde hdc hdm hom m N hN hEven f cap hcap
  let z := (N:ℝ)^(19/96:ℝ)
  let w := (N:ℝ)^(nu * beta^2)
  let L := (N:ℝ)^(nu * beta)
  let S := parent6 d m N f
  let T := policy (width r) n d m N f
  have hNaN : Na ≤ N := (le_max_left _ _).trans hN
  have hNbN : Nb ≤ N := (le_max_right _ _).trans hN
  have hN2 : 2 ≤ N := hNa.trans hNaN
  have hNr : 1 < (N:ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hlog : 0 < Real.log (N:ℝ) := Real.log_pos hNr
  have hs : 0 < singularSeries N := singularSeries_pos N
  have hz : (N:ℝ)^mu ≤ z :=
    Real.rpow_le_rpow_of_exponent_le hNr.le (by norm_num [mu])
  have hraw := ha d hde hdc hdm hom m N hNaN hEven f cap z hz hcap
  change (∑ c : Cell, cellIntegral c) - eps/2 <
    (raw S N cap 0 z - raw T N cap 0 z) * Real.log (N:ℝ) / singularSeries N at hraw
  rw [sub_mul,sub_div] at hraw
  have hproj := hbeta N hNbN hEven cap (by simpa only [hnr] using hcap) (T false)
  dsimp only at hproj
  rw [hnr] at hproj
  change physical T N cap w z L ≤
    raw T N cap 0 z + (eps/2)*singularSeries N/Real.log (N:ℝ) at hproj
  have hscaled := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hproj hlog.le) hs.le
  have hscale : (raw T N cap 0 z + (eps/2)*singularSeries N/Real.log (N:ℝ)) *
      Real.log (N:ℝ) / singularSeries N =
      raw T N cap 0 z * Real.log (N:ℝ) / singularSeries N + eps/2 := by
    field_simp [hs.ne',hlog.ne'] <;> ring
  rw [hscale] at hscaled
  change 1 < w ∧ w ≤ z ∧
    physical T N cap w z L * Real.log (N:ℝ) / singularSeries N <
      raw S N cap 0 z * Real.log (N:ℝ) / singularSeries N -
        (∑ c : Cell, cellIntegral c) + eps
  refine ⟨Real.one_lt_rpow hNr (mul_pos hnu (sq_pos_of_pos hb)),?_,?_⟩
  · apply Real.rpow_le_rpow_of_exponent_le hNr.le
    simpa only [hnr] using mul_le_mul_of_nonneg_left hbr hnu.le
  · linarith only [hraw,hscaled]

end
end ImbalancedChen.P1Full87ActualPhysicalGain

