import ImbalancedChen.P1Full87ActualIntegralGain
import ImbalancedChen.P1Full87ActualPhysicalSupport
import ImbalancedChen.P1HistoricalFifthFiniteFallbackArchivePayment
import ImbalancedChen.ActualFirstExitDensityProjection

/-!
One pre-N schedule for the actual Full87 density, with the finite fallback
mesh chosen before the small-prime parameter. The original integral gain,
finite fallback payment and presieve projection each use one third of an
arbitrary positive tolerance. The current rounded eighth policy and its
literal actualSmallRoughRho occur in the density, majorant and support.

Frozen manuscript: b09e5791235ea2249ebc100db9d728251b276efa,
sieve-appendix.tex, sv:eighth-density and sv:finite-realization, especially
the one-policy projection and pre-N order of choices. This supplies scalar
room below the finite native mask reserve; it does not prove a later box
realization, tensor factorization, signed PP, or the all22 numerical ledger.
The original fourth wire records remain an explicit input: their integer
geometry is checked, while authentication of the complete payload remains
a separate obligation. Verification receipts are tracked separately.
-/
namespace ImbalancedChen.P1Full87ActualJointDensity
noncomputable section
open scoped Classical BigOperators
open VariableEnvelope (mu)
open P1OriginalPrefixRowDecodeSoundness (FourthWireRow)
open P1HistoricalFifthCommonSourceData (sourceData)
open P1HistoricalFifthFiniteFallbackArchivePayment
  (rowsFromRecords admissionFromRecords admissionFromRecords_geometry actual_fifth_geometry)
open P1HistoricalFifthFiniteFallbackArchivePreservation (exists_fifth_raw_density_payment)
open P1HistoricalFifthFiniteFallbackPolicy (sigma sigma_pos)
open P1OriginalFifthGrid400RefinedFullBoxCover (refinedMesh)
open P1Full87ActualFiniteEighth (parent6 policy)
open P4AOriginalFull87HistoryCore (width)
open P4AOriginalFull87SourceDictionary (Cell)
open P4AOriginalFull87SourcePrimeTests (cellIntegral)
open P4AOriginalVariableFifthPhysicalLedger (raw physical)

attribute [local irreducible] P1HistoricalFifthIndexBridge.archiveRow
attribute [local irreducible] ImbalancedChen.Data.P1HistoricalFifthSavedTableData.rows

/-- The actual finite Full87 coefficient has the original 87-integral
gain against its ideal sixth parent, with one arbitrary total error.
All source resolutions, the fallback mesh and beta are chosen before N.
The same beta respects the finite native reserve and the support budget. -/
theorem exists_actual_finite_presieve_source_gain
    (records : List FourthWireRow) (nu eta betaMax : ℝ)
    (hnu : 0 < nu) (heta : 0 < eta) (hMax : 0 < betaMax) :
    ∃ r0 : ℕ, ∀ r ≥ r0, ∃ n0 : ℕ, ∀ n ≥ n0,
    ∃ e0 : ℝ, 0 < e0 ∧ ∀ e : ℚ, 0 < (e:ℝ) → (e:ℝ) < e0 →
    ∀ chi : ℝ, 0 < chi → chi < (e:ℝ)/10 →
    ∃ q0 : ℕ, 0 < q0 ∧ ∀ q ≥ q0, ∀ omega : ℝ, omega ≤ 1/100 →
    let d := sourceData (rowsFromRecords records) (admissionFromRecords records) e q chi omega
    ∃ m : ℕ, 2 ≤ m ∧ ∃ beta : ℝ, 0 < beta ∧ beta < 1/8 ∧ beta < betaMax ∧
      nu*beta < 1/1000 ∧ nu*beta < sigma m/128 ∧
      ∃ N0 : ℕ, 2 ≤ N0 ∧ ∀ N ≥ N0, Even N →
        let w := (N:ℝ)^(nu*beta^2)
        let z := (N:ℝ)^(19/96:ℝ)
        let L := (N:ℝ)^(nu*beta)
        let P := policy (width r) n d m N true
        let moduli := actualSmallRoughModuli (P false) N N w z
        let rho := actualSmallRoughRho (P false) N N w z L
        1 < w ∧ 1 < L ∧ w ≤ z ∧ w ≤ L ∧ z ≤ (N:ℝ) ∧
        physicalDensitySum moduli rho * Real.log (N:ℝ) / singularSeries N <
          raw (parent6 d m N false) N N 0 z * Real.log (N:ℝ) / singularSeries N -
            (∑ c : Cell, cellIntegral c) + eta ∧
        (∀ k : ℤ, actualSmallRoughIndicator N z k ≤
          physicalDivisorSum moduli rho k.natAbs) ∧
        (∀ b : ℕ, rho b ≠ 0 → (b:ℝ) < (N:ℝ)^(nu*beta + 299/500:ℝ)) ∧
        (∀ b : ℕ, rho b ≠ 0 → (b:ℝ) < (N:ℝ)^(599/1000:ℝ)) := by
  have hthird : 0 < eta/3 := div_pos heta (by norm_num)
  obtain ⟨r0,hr0⟩ :=
    P1Full87ActualIntegralGain.exists_ordinary_source_gain (eta/3) hthird
  refine ⟨r0,?_⟩
  intro r hr
  obtain ⟨n0,hn0⟩ := hr0 r hr
  refine ⟨n0,?_⟩
  intro n hn
  obtain ⟨e0,he0,He⟩ := hn0 n hn
  refine ⟨min e0 ((3/256:ℝ)/100),lt_min he0 (by norm_num),?_⟩
  intro e he hee chi hchi hchie
  have hee0 : (e:ℝ) < e0 := hee.trans_le (min_le_left _ _)
  have hes : (e:ℝ) < (3/256:ℝ)/100 := hee.trans_le (min_le_right _ _)
  obtain ⟨m0,Na,hNa,Ha⟩ := He e he hee0 chi hchi hchie.le
  refine ⟨m0+1,by omega,?_⟩
  intro q hq omega homega
  let d := sourceData (rowsFromRecords records) (admissionFromRecords records) e q chi omega
  have hdm : m0 ≤ d.m := by
    change m0 ≤ refinedMesh q
    unfold refinedMesh
    omega
  have h4 : ∀ a ∈ d.rows4, d.licensed4 a → a.Geometry := by
    intro a _ ha
    exact admissionFromRecords_geometry records a ha
  obtain ⟨m,Nf,hm,hNf,Hf⟩ := exists_fifth_raw_density_payment d he hes hchie h4
    (actual_fifth_geometry (rowsFromRecords records) (admissionFromRecords records)
      e q chi omega) (eta/3) hthird
  let E := min betaMax (min ((1/1000:ℝ)/nu) (sigma m/(128*nu)))
  have hE : 0 < E := lt_min hMax
    (lt_min (div_pos (by norm_num) hnu) (div_pos (sigma_pos m) (by positivity)))
  have hnr : nu*((19/96:ℝ)/nu) = (19/96:ℝ) := by
    field_simp [hnu.ne'] <;> ring
  obtain ⟨beta,hb,hb8,hbE,hbr,Nb,hNb,Hb⟩ :=
    exists_actualSmallRoughRho_density_le_full_reserve nu ((19/96:ℝ)/nu)
      (eta/3) E hnu (div_pos (by norm_num) hnu) hthird hE
  have hbMax : beta < betaMax := hbE.trans_le (min_le_left _ _)
  have hbSmall : nu*beta < 1/1000 := by
    have h := hbE.trans_le ((min_le_right betaMax _).trans (min_le_left _ _))
    have H := (lt_div_iff₀ hnu).mp h
    linarith only [H]
  have hbSigma : nu*beta < sigma m/128 := by
    have h := hbE.trans_le ((min_le_right betaMax _).trans (min_le_right _ _))
    have H := (lt_div_iff₀ (show 0 < 128*nu by positivity)).mp h
    linarith only [H]
  refine ⟨m,hm,beta,hb,hb8,hbMax,hbSmall,hbSigma,max Na (max Nf Nb),
    hNa.trans (le_max_left _ _),?_⟩
  intro N hN hEven
  have hNaN : Na ≤ N := (le_max_left _ _).trans hN
  have hNfN : Nf ≤ N := (le_max_left Nf Nb).trans ((le_max_right _ _).trans hN)
  have hNbN : Nb ≤ N := (le_max_right Nf Nb).trans ((le_max_right _ _).trans hN)
  have hN2 : 2 ≤ N := hNa.trans hNaN
  have hNr : (1:ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hlog : 0 < Real.log (N:ℝ) := Real.log_pos hNr
  have hs : 0 < singularSeries N := singularSeries_pos N
  have hde : 0 ≤ d.e := by change (0:ℚ) ≤ e; exact_mod_cast he.le
  let w := (N:ℝ)^(nu*beta^2)
  let z := (N:ℝ)^(19/96:ℝ)
  let L := (N:ℝ)^(nu*beta)
  let S := parent6 d m N false
  let F := policy (width r) n d m N false
  let T := policy (width r) n d m N true
  have hw : 1 < w := Real.one_lt_rpow hNr (mul_pos hnu (sq_pos_of_pos hb))
  have hL : 1 < L := Real.one_lt_rpow hNr (mul_pos hnu hb)
  have hwz : w ≤ z := by
    apply Real.rpow_le_rpow_of_exponent_le hNr.le
    simpa only [hnr] using mul_le_mul_of_nonneg_left hbr hnu.le
  have hwL : w ≤ L := by
    apply Real.rpow_le_rpow_of_exponent_le hNr.le
    apply mul_le_mul_of_nonneg_left _ hnu.le
    nlinarith [mul_nonneg hb.le (show 0 ≤ 1-beta by linarith)]
  have hzN : z ≤ (N:ℝ) := by
    simpa only [z,Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hNr.le
      (by norm_num : (19/96:ℝ) ≤ 1)
  have hmu : (N:ℝ)^mu ≤ z :=
    Real.rpow_le_rpow_of_exponent_le hNr.le (by norm_num [mu])
  have hraw := Ha d rfl rfl hdm homega m N hNaN hEven false N z hmu hzN
  change (∑ c : Cell, cellIntegral c) - eta/3 <
    (raw S N N 0 z - raw F N N 0 z) * Real.log (N:ℝ) / singularSeries N at hraw
  rw [sub_mul,sub_div] at hraw
  have hdifference := P1Full87ActualOwnerCoverage.finite_eighth_raw_difference_eq_fifth
    (width r) n d m N hNr.le
  change raw F N N 0 z - raw T N N 0 z = _ at hdifference
  have hf := Hf N hNfN hEven
  rw [← hdifference] at hf
  have hfNorm : raw T N N 0 z * Real.log (N:ℝ) / singularSeries N <
      raw F N N 0 z * Real.log (N:ℝ) / singularSeries N + eta/3 := by
    have h := (abs_lt.mp hf).1
    rw [sub_mul,sub_div] at h
    linarith only [h]
  have hproj := Hb N hNbN hEven N (by simpa only [hnr] using hzN) (T false)
  dsimp only at hproj
  rw [hnr] at hproj
  change physical T N N w z L ≤
    raw T N N 0 z + (eta/3)*singularSeries N/Real.log (N:ℝ) at hproj
  have hscaled := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hproj hlog.le) hs.le
  have hscale : (raw T N N 0 z + (eta/3)*singularSeries N/Real.log (N:ℝ)) *
      Real.log (N:ℝ) / singularSeries N =
      raw T N N 0 z * Real.log (N:ℝ) / singularSeries N + eta/3 := by
    field_simp [hs.ne',hlog.ne'] <;> ring
  rw [hscale] at hscaled
  refine ⟨hw,hL,hwz,hwL,hzN,?_,?_,?_,?_⟩
  · change physical T N N w z L * Real.log (N:ℝ) / singularSeries N <
      raw S N N 0 z * Real.log (N:ℝ) / singularSeries N -
        (∑ c : Cell, cellIntegral c) + eta
    linarith only [hraw,hfNorm,hscaled]
  · intro k
    exact actualSmallRoughRho_majorant (T false) N N w z L hL hwL hwz hzN k
  · intro b hb0
    exact P1Full87ActualPhysicalSupport.actualRho_lt_theta_add
      (width r) n d hde m N N true w z (nu*beta) L hN2 le_rfl hb0
  · intro b hb0
    exact P1Full87ActualPhysicalSupport.actualRho_lt_inflatedTheta
      (width r) n d hde m N N true w z (nu*beta) L hN2 hbSmall.le le_rfl hb0

end
end ImbalancedChen.P1Full87ActualJointDensity
