import ImbalancedChen.P5U6ManuscriptCornerWallMass
import ImbalancedChen.P5zMarkedPrimeFamilyCorrections
import ImbalancedChen.P5OriginalS1PositiveCosts
import ImbalancedChen.P4BPrimitiveModulusEndpoints

/-! The actual D5- positive count with the same compact upper coefficient
used by the first-stage positive costs. -/

namespace ImbalancedChen.P5U6CausalLevelGeometry

noncomputable section

open Filter Finset
open scoped Classical BigOperators Topology

/-- The full positive smooth source, with the original lower trim and
the thin physical upper collar. -/
def manuscriptWSeedCornerSmoothWeight (kappa width : ℝ) (r N : ℕ)
    (w : Fin (5 + r) → Fin (N + 1)) : ℝ :=
  manuscriptWSeedCornerSmoothProfile N ((N : ℝ) ^ (1 - kappa)) width
    ((N : ℝ) / Real.log (N : ℝ) ^ 2) (fun i => (w i).val)

private theorem manuscriptCorner_eventually_smooth_auxiliary_costs
    (r : ℕ) {kappa width theta epsilon : ℝ}
    (hwidth : 0 < width) (hwFloor : width ≤ (a / (227 / 50)) / 2)
    (htheta : theta < 1) (heps : 0 < epsilon) :
    ∀ᶠ N : ℕ in atTop, ∀ Q : Finset ℕ, ∀ rho : ℕ → ℝ,
      Q ⊆ Finset.Icc 1 N → (∀ q ∈ Q, |rho q| ≤ 1) →
      let T := Part3.labelledPrimeTuples (5 + r) N
      let V := manuscriptWSeedCornerSmoothWeight kappa width r N
      |p5z_labelledCoprimeCorrection T Part3.labelledProduct V Q rho| +
        p5z_labelledSmallPrimeMass T Part3.labelledProduct V N ⌈(N : ℝ) ^ theta⌉₊ ≤
        epsilon * singularNormalization N := by
  let k := 5 + r
  let T (N : ℕ) := Part3.labelledPrimeTuples k N
  let V := manuscriptWSeedCornerSmoothWeight kappa width r
  let eta := (a / (227 / 50)) / 2
  have he : 0 < eta := by norm_num [eta, a]
  let C : ℝ := 32 * (k : ℝ) * (k ^ k : ℕ)
  let A (N : ℕ) := (T N).filter (fun w => Part3.labelledProduct w ≤ N)
  have hv (N : ℕ) (w : Fin k → Fin (N + 1)) : 0 ≤ V N w ∧ V N w ≤ 1 :=
    manuscriptWSeedCornerSmoothProfile_bounds _ _ _ _ _
  have hsmall := p5z_eventually_marked_smallPrimeMass_le_ceil A V
    (fun N => Finset.filter_subset _ _) 1 zero_le_one (fun N w _ => (hv N w).2)
    (fun N w hw => (Finset.mem_filter.mp hw).2) theta htheta (epsilon / 2) (half_pos heps)
  have hpow := eventually_powerLog_le_singularNormalization C (1 - eta) 1 (by linarith)
    (epsilon / 2) (half_pos heps)
  have hlogEv : ∀ᶠ N : ℕ in atTop, (1 : ℝ) ≤ Real.log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop _)
  filter_upwards [hsmall, hpow, hlogEv, eventually_ge_atTop (2 : ℕ)] with N hsmallN hpowN hlogN hN
  intro Q rho hQ hrho
  dsimp only
  change |p5z_labelledCoprimeCorrection (T N) Part3.labelledProduct (V N) Q rho| +
    p5z_labelledSmallPrimeMass (T N) Part3.labelledProduct (V N) N _ ≤ _
  let S := (T N).filter (fun w => V N w ≠ 0)
  have hS : S ⊆ T N := Finset.filter_subset _ _
  have hN1 : 1 < N := by omega
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN1
  have hNpos := zero_lt_one.trans hNr
  have hlog := Real.log_pos hNr
  let Y := (N : ℝ) ^ (1 - kappa)
  let collar := (N : ℝ) / Real.log (N : ℝ) ^ 2
  have hc : 0 < collar := div_pos hNpos (pow_pos hlog 2)
  have hY : 0 < Y := Real.rpow_pos_of_pos hNpos _
  have hcol : collar ≤ (N : ℝ) := (div_le_iff₀ (pow_pos hlog 2)).mpr
    (le_mul_of_one_le_right hNpos.le (one_le_pow₀ hlogN))
  have hsupport (w) (hw : w ∈ S) :
      (∀ i, (N : ℝ) ^ eta ≤ ((w i).val : ℝ)) ∧ Part3.labelledProduct w ≤ 2 * N := by
    obtain ⟨hwT, hV⟩ := Finset.mem_filter.mp hw
    have hp (i) : 0 < ((w i).val : ℝ) := Nat.cast_pos.mpr ((Finset.mem_filter.mp hwT).2 i).pos
    obtain ⟨hlo, _, hhi⟩ := manuscriptWSeedCornerSmoothProfile_support hN1 hwidth hY hc hp hV
    refine ⟨fun i => (Real.rpow_le_rpow_of_exponent_le hNr.le (by dsimp [eta]; linarith)).trans (hlo i).le, ?_⟩
    have hprod : (∏ i, ((w i).val : ℝ)) = (Part3.labelledProduct w : ℝ) := (Nat.cast_prod _ _).symm
    rw [hprod] at hhi
    exact_mod_cast (show (Part3.labelledProduct w : ℝ) ≤ 2 * (N : ℝ) by linarith)
  have hcard : S.card ≤ (2 * N) * k ^ k := by
    have hmap (w) (hw : w ∈ S) : Part3.labelledProduct w ∈ Finset.Icc 1 (2 * N) :=
      Finset.mem_Icc.mpr ⟨Finset.prod_pos (fun i _ => ((Finset.mem_filter.mp (hS hw)).2 i).pos),
        (hsupport w hw).2⟩
    simpa using manuscriptCorner_labelled_card_le_of_product_mem S hS _ hmap
  have hmass : p5z_labelledMass S (V N) ≤ 2 * (N : ℝ) * (k ^ k : ℕ) := by
    calc
      _ ≤ ∑ _w ∈ S, (1 : ℝ) := Finset.sum_le_sum (fun w _ => (hv N w).2)
      _ = (S.card : ℝ) := by simp
      _ ≤ _ := by exact_mod_cast hcard
  have hcop := p5z_marked_abs_correction_le_mass S hS (V N) (fun w _ => (hv N w).1)
    ((N : ℝ) ^ eta) (Real.rpow_pos_of_pos hNpos _) (fun w hw => (hsupport w hw).1)
    Q N hQ rho 1 zero_le_one hrho
  have hcopmass : |p5z_labelledCoprimeCorrection S Part3.labelledProduct (V N) Q rho| ≤
      (epsilon / 2) * singularNormalization N := by
    have hNle : (1 : ℝ) ≤ N := hNr.le
    rw [one_mul, max_eq_right hNle] at hcop
    have hratio := mul_le_mul_of_nonneg_left (show 1 + Real.log (N : ℝ) ≤ 2 * Real.log N by linarith)
      (show 0 ≤ 8 * (k : ℝ) / (N : ℝ) ^ eta by positivity)
    have hB : 0 ≤ 8 * (k : ℝ) / (N : ℝ) ^ eta * (1 + Real.log (N : ℝ)) := by positivity
    calc
      _ ≤ _ := hcop
      _ ≤ (8 * (k : ℝ) / (N : ℝ) ^ eta * (2 * Real.log N)) * (2 * (N : ℝ) * (k ^ k : ℕ)) :=
        mul_le_mul hratio hmass (Finset.sum_nonneg (fun w _ => (hv N w).1))
          (by positivity)
      _ = C * (N : ℝ) ^ (1 - eta) * Real.log (N : ℝ) ^ 1 := by
        rw [Real.rpow_sub hNpos, Real.rpow_one, pow_one]
        dsimp only [C]
        ring
      _ ≤ _ := hpowN
  have hmassEq : p5z_labelledMass S (V N) = p5z_labelledMass (T N) (V N) := by
    unfold p5z_labelledMass
    dsimp only [S]
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl (fun w _ => by by_cases hz : V N w = 0 <;> simp [hz])
  have hcopEq (q : ℕ) : p5z_labelledCoprimeMass S Part3.labelledProduct (V N) q =
      p5z_labelledCoprimeMass (T N) Part3.labelledProduct (V N) q := by
    unfold p5z_labelledCoprimeMass
    dsimp only [S]
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl (fun w _ => by by_cases hz : V N w = 0 <;> simp [hz])
  have hsmallEq : p5z_labelledSmallPrimeMass (A N) Part3.labelledProduct (V N) N ⌈(N : ℝ) ^ theta⌉₊ =
      p5z_labelledSmallPrimeMass (T N) Part3.labelledProduct (V N) N ⌈(N : ℝ) ^ theta⌉₊ := by
    unfold p5z_labelledSmallPrimeMass
    dsimp only [A]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro w _
    by_cases h : Part3.labelledProduct w ≤ N
    · rw [if_pos h]
    · rw [if_neg h, if_neg (fun hs => h hs.1.le)]
  unfold p5z_labelledCoprimeCorrection at hcopmass
  simp only [hmassEq, hcopEq] at hcopmass
  change |p5z_labelledCoprimeCorrection (T N) Part3.labelledProduct (V N) Q rho| ≤ _ at hcopmass
  rw [hsmallEq] at hsmallN
  linarith only [hcopmass, hsmallN]

/-- The actual compact upper coefficient used by the first-stage positive
costs supplies the same active modulus scope, unit bound, and majorant. -/
theorem manuscript_compactUpper_active_scope
    {e h precision : ℝ} {m N : ℕ} (he : e ≤ 1 / 384) (hp : 0 < precision)
    (hreserve : precision ≤ 2 * e) (hN : 4 ≤ N) :
    let policy := fun N => actualExtendedThirdCompactUpperPolicy e h m N false
    let Q := attachedUpperModuli 1 thirdPrefixRho precision policy id
    let rho := attachedUpperCoefficient 1 thirdPrefixRho precision policy id
    let D := p5z_activeModuli (Q N) (rho N)
    D ⊆ Finset.Icc 1 N ∧ (∀ q ∈ D, |rho N q| ≤ 1) ∧
      ∀ n : ℕ, (if Nat.Coprime n (sieveProduct N ⌈(N : ℝ) ^ thirdPrefixRho⌉₊) then (1 : ℝ) else 0) ≤
        physicalDivisorSum D (rho N) n := by
  intro policy Q rho D
  have hNr : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hD : D ⊆ Finset.Icc 1 N := by
    intro q hq
    obtain ⟨hqQ, hqr⟩ := Finset.mem_filter.mp hq
    have hqpos := P4BPrimitiveModulusEndpoints.attachedUpperModuli_pos
      1 thirdPrefixRho precision policy id N hqQ
    have hqR := P4ACompactCoefficientSupportExponent.attachedUpperCoefficient_ne_zero_lt_theta
      e h precision m N id (by omega) he hreserve hqr
    have hle : (q : ℝ) ≤ N := hqR.le.trans (by
      nth_rw 2 [← Real.rpow_one (N : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hNr.le (by norm_num [thirdPrefixTheta]))
    exact Finset.mem_Icc.mpr ⟨hqpos, Nat.cast_le.mp hle⟩
  have hb (q : ℕ) (_ : q ∈ D) : |rho N q| ≤ 1 :=
    actualSmallRoughRho_abs_le_one (policy N) N N _ _ _ q
  let z := ⌈(N : ℝ) ^ thirdPrefixRho⌉₊
  have hprec : precision ≤ 1 := by linarith only [he, hreserve]
  have hsq : precision ^ 2 ≤ thirdPrefixRho := by
    apply (pow_le_pow_left₀ hp.le (by linarith only [he, hreserve] : precision ≤ 1 / 192) 2).trans
    norm_num [thirdPrefixRho]
  have hcap : (N : ℝ) ^ ((1 : ℝ) * thirdPrefixRho) ≤ (id N : ℝ) := by
    simpa only [id_eq, Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hNr.le (by norm_num [thirdPrefixRho] :
        (1 : ℝ) * thirdPrefixRho ≤ 1)
  have hmajor (n : ℕ) : (if Nat.Coprime n (sieveProduct N z) then (1 : ℝ) else 0) ≤
      physicalDivisorSum D (rho N) n := by
    rw [p5z_active_physicalDivisorSum]
    have hb := attachedUpperCoefficient_majorant (by norm_num : (0 : ℝ) < 1) hp hprec hsq
      policy id (by omega) hcap n
    simpa only [one_mul, z] using hb
  exact ⟨hD, hb, hmajor⟩

open P2EnhancedTwentyOneTrimError (cleanCount) in
open P2EnhancedTwentyOneSameQWeighted (Theta Theta_pos cutoff) in
open P2SeedOmegaLiteralFibre (omegaCap) in
open P2SeedOmegaLiteralFunctional (badMassLog) in
open P5OriginalCoefficientArithmetic (K0) in
open Wu2008DoubleSieve in
/-- The first-stage compact upper coefficient consumes the actual D5-
profile. The remaining inputs are its adopted K0 density and the signed
sum over the same original rank labels and physical moduli. -/
theorem exists_manuscriptWSeedCorner_count_le_of_compact_upper
    {e h precision : ℝ} {m : ℕ} (he : e ≤ 1 / 384) (hp : 0 < precision)
    (hreserve : precision ≤ 2 * e) (kappa epsilon : ℝ) (hkappa : 0 < kappa) (heps : 0 < epsilon) :
    let policy := fun N => actualExtendedThirdCompactUpperPolicy e h m N false
    let Q := attachedUpperModuli 1 thirdPrefixRho precision policy id
    let rho := attachedUpperCoefficient 1 thirdPrefixRho precision policy id
    let R := Finset.range (⌊(a / (227 / 50))⁻¹⌋₊ + 1 - 5)
    (∀ᶠ N : ℕ in atTop, Even N → physicalDensitySum (Q N) (rho N) ≤
      K0 * (singularSeries N / Real.log (N : ℝ))) →
    ∃ width : ℝ, 0 < width ∧ width ≤ (a / (227 / 50)) / 2 ∧
      ((∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, Even N →
          |∑ r ∈ R, Part3.primeProductSignedError (5 + r) N N (Q N) (rho N)
            (manuscriptWSeedCornerSmoothWeight kappa width r N)| ≤ C * N / Real.log (N : ℝ) ^ 3) →
        ∀ᶠ N : ℕ in atTop, Even N →
          (∑ t ∈ manuscriptRows N (fun _ => False), ∑ q ∈ manuscriptWSeedPrimes N t,
            ∑ p ∈ manuscriptWSeedCornerPairs N t q,
              let b := t.1 * t.2 * q
              cleanCount N b (b * p.1 * p.2) (cutoff (manuscriptPrimeLevel N t) b (227 / 50))) ≤
            (K0 * omegaCap * (227 / 50) / 4 * badMassLog + epsilon) *
              (∑ t ∈ manuscriptRows N (fun _ => False), ∑ q ∈ manuscriptWSeedPrimes N t,
                Theta N (manuscriptPrimeLevel N t) {t.1 * t.2 * q} (fun _ => 1)) +
              epsilon * singularNormalization N) := by
  intro policy Q rho R hdensity
  have hK : 0 < K0 := by norm_num [K0]
  let delta := epsilon / (K0 + 4)
  have hdelta : 0 < delta := div_pos heps (by positivity)
  have hbudget : delta * (K0 + 4) = epsilon := div_mul_cancel₀ _ (by positivity)
  obtain ⟨widthMax, hwidthMax, hmass⟩ := exists_manuscriptWSeedCornerSmooth_mass_le_theta delta hdelta
  let width := min widthMax ((a / (227 / 50)) / 2)
  have hwidth : 0 < width := lt_min hwidthMax (by norm_num [a])
  have hwa : width ≤ widthMax := min_le_left _ _
  have hwb : width ≤ (a / (227 / 50)) / 2 := min_le_right _ _
  refine ⟨width, hwidth, hwb, ?_⟩
  intro hPP
  obtain ⟨C, _, hPP⟩ := hPP
  have hR : R.Nonempty := ⟨0, Finset.mem_range.mpr (by norm_num [R, a])⟩
  have hRpos : 0 < (R.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hR)
  let d := delta / (R.card : ℝ)
  have hd : 0 < d := div_pos hdelta hRpos
  have haux := (eventually_all_finset R).mpr (fun r _ =>
    manuscriptCorner_eventually_smooth_auxiliary_costs (kappa := kappa) r hwidth hwb
      (show thirdPrefixRho < 1 by norm_num [thirdPrefixRho]) hd)
  have hlow := eventually_manuscriptWSeedCorner_count_le_smooth kappa width delta hkappa hwidth hdelta
  have hP := p5z_eventually_logCube_le_singularNormalization C delta hdelta
  filter_upwards [hmass, haux, hlow, hP, hPP, hdensity, eventually_ge_atTop (4 : ℕ)]
    with N hmassN hauxN hlowN hPN hPPN hdN hN
  intro heven
  have hN1 : 1 < N := by omega
  have hN0 : 0 < N := by omega
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN1
  have hnpos := zero_lt_one.trans hNr
  have hlog := Real.log_pos hNr
  let Y := (N : ℝ) ^ (1 - kappa)
  let collar := (N : ℝ) / Real.log (N : ℝ) ^ 2
  have hY : 0 < Y := Real.rpow_pos_of_pos hnpos _
  have hc : 0 < collar := div_pos hnpos (pow_pos hlog 2)
  let D := p5z_activeModuli (Q N) (rho N)
  let z := ⌈(N : ℝ) ^ thirdPrefixRho⌉₊
  obtain ⟨hD, hb, hmajor⟩ := manuscript_compactUpper_active_scope (h := h) (m := m) he hp hreserve hN
  let T (r : ℕ) := Part3.labelledPrimeTuples (5 + r) N
  let V (r : ℕ) := manuscriptWSeedCornerSmoothWeight kappa width r N
  let M := ∑ r ∈ R, p5z_labelledMass (T r) (V r)
  let theta := ∑ t ∈ manuscriptRows N (fun _ => False), ∑ q ∈ manuscriptWSeedPrimes N t,
    Theta N (manuscriptPrimeLevel N t) {t.1 * t.2 * q} (fun _ => 1)
  let A := omegaCap * (227 / 50) / 4 * badMassLog
  have hv (r : ℕ) (w : Fin (5 + r) → Fin (N + 1)) : 0 ≤ V r w :=
    (manuscriptWSeedCornerSmoothProfile_bounds _ _ _ _ _).1
  have hM : 0 ≤ M := Finset.sum_nonneg (fun r _ => Finset.sum_nonneg (fun w _ => hv r w))
  have htheta : 0 ≤ theta := by
    apply Finset.sum_nonneg
    intro t ht
    apply Finset.sum_nonneg
    intro q hq
    obtain ⟨hb, hU, _, _, _, _⟩ := manuscriptWSeed_comparison_admitted hN1 ht hq
    let b := t.1 * t.2 * q
    exact (Theta_pos hN (manuscriptPrimeLevel N t) {b} (fun _ => 1)
      (fun d hd => (Finset.mem_singleton.mp hd).symm ▸ hb) (fun _ _ => zero_le_one)
      (fun d hd => (Finset.mem_singleton.mp hd).symm ▸ hU)
      ⟨b, Finset.mem_singleton_self _, zero_lt_one⟩).le
  have hmass' : (singularSeries N / Real.log N) * M ≤
      (A + delta) * theta + delta * singularNormalization N := by
    have h := hmassN Y width collar hY hwidth hwa hc le_rfl
    rw [wuSingularSeries_eq_liu N hN0, ← currentChen_singularSeries_eq_liuSingularSeries] at h
    exact h
  have hdensity' : physicalDensitySum D (rho N) ≤ K0 * (singularSeries N / Real.log N) := by
    rw [p5z_active_physicalDensitySum]
    exact hdN heven
  have hmain : M * physicalDensitySum D (rho N) ≤
      K0 * ((A + delta) * theta + delta * singularNormalization N) := by
    calc
      _ ≤ M * (K0 * (singularSeries N / Real.log N)) := mul_le_mul_of_nonneg_left hdensity' hM
      _ = K0 * ((singularSeries N / Real.log N) * M) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hmass' hK.le
  have hcorr : (∑ r ∈ R, (p5z_labelledCoprimeCorrection (T r) Part3.labelledProduct (V r) D (rho N) +
      p5z_labelledSmallPrimeMass (T r) Part3.labelledProduct (V r) N z)) ≤
        delta * singularNormalization N := by
    calc
      _ ≤ ∑ _r ∈ R, d * singularNormalization N := by
        apply Finset.sum_le_sum
        intro r hr
        exact (add_le_add (le_abs_self _) le_rfl).trans (hauxN r hr D (rho N) hD hb)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; dsimp only [d]; field_simp [hRpos.ne']
  have hPP' : (∑ r ∈ R, p5z_labelledDistributionError (T r) Part3.labelledProduct (V r) N D (rho N)) ≤
      delta * singularNormalization N := by
    simp only [T, V, p5z_labelledDistributionError_eq_primeProductSignedError, D, p5z_active_primeProductSignedError]
    exact (le_abs_self _).trans ((hPPN heven).trans hPN)
  have hsieve : (∑ r ∈ R, p5z_labelledPrimeMass (T r) Part3.labelledProduct (V r) N) ≤
      K0 * ((A + delta) * theta + delta * singularNormalization N) +
        2 * delta * singularNormalization N := by
    have hfin := Finset.sum_le_sum (s := R) (fun r _ =>
      p5z_labelledPrimeMass_le_distance_main_add_errors (T r) Part3.labelledProduct (V r) N z D
        (rho N) (fun w _ => hv r w) hmajor)
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul] at hfin
    rw [Finset.sum_add_distrib] at hcorr
    change _ ≤ M * physicalDensitySum D (rho N) + _ + _ + _ at hfin
    linarith only [hfin, hmain, hcorr, hPP']
  have hlow' := hlowN heven collar hc
  have htest (r : ℕ) : p5z_labelledPrimeMass (T r) Part3.labelledProduct (V r) N =
      ∑ w ∈ T r, V r w * (if (N - Part3.labelledProduct w).Prime then (1 : ℝ) else 0) := by
    unfold p5z_labelledPrimeMass
    apply Finset.sum_congr rfl
    intro w _
    by_cases hp : (N - Part3.labelledProduct w).Prime
    · have hlt : Part3.labelledProduct w < N := Nat.sub_pos_iff_lt.mp hp.pos
      simp [hp, hlt]
    · simp [hp]
  have hbound : (∑ t ∈ manuscriptRows N (fun _ => False), ∑ q ∈ manuscriptWSeedPrimes N t,
      ∑ p ∈ manuscriptWSeedCornerPairs N t q,
        let b := t.1 * t.2 * q
        cleanCount N b (b * p.1 * p.2) (cutoff (manuscriptPrimeLevel N t) b (227 / 50))) ≤
      (∑ r ∈ R, p5z_labelledPrimeMass (T r) Part3.labelledProduct (V r) N) +
        delta * singularNormalization N := by
    simp_rw [htest]
    exact hlow'
  have hpayTheta : K0 * (A + delta) * theta ≤ (K0 * A + epsilon) * theta :=
    mul_le_mul_of_nonneg_right (by nlinarith only [hbudget, hdelta]) htheta
  have hH : 0 ≤ singularNormalization N := by
    unfold singularNormalization
    exact div_nonneg (mul_nonneg (singularSeries_pos N).le (Nat.cast_nonneg _)) (sq_nonneg _)
  have hpayH : (K0 + 3) * delta * singularNormalization N ≤ epsilon * singularNormalization N :=
    mul_le_mul_of_nonneg_right (by nlinarith only [hbudget, hdelta]) hH
  change _ ≤ (K0 * omegaCap * (227 / 50) / 4 * badMassLog + epsilon) * theta +
    epsilon * singularNormalization N
  have hcoef : K0 * omegaCap * (227 / 50) / 4 * badMassLog = K0 * A := by dsimp only [A]; ring
  rw [hcoef]
  nlinarith only [hbound, hsieve, hpayTheta, hpayH]

end

end ImbalancedChen.P5U6CausalLevelGeometry
