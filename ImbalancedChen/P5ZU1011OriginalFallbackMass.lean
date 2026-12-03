import ImbalancedChen.P5ZU1011OriginalFallbackPositive
import ImbalancedChen.P5ZU1011SameRhoActualMaskDensityIntegral
import ImbalancedChen.P5OriginalJointPresievedNativeReduction
import MathlibNt.Wu2008DoubleSieve.NonunitRoughUniformCore

/-! The zero-tag switched main term on the original joint source. -/

namespace ImbalancedChen.P5Z.U1011OriginalFallback

noncomputable section

open Finset Filter Topology MeasureTheory LiLiuPrereqBuchstab Wu2008DoubleSieve
open scoped Classical BigOperators
open P5U1011JointOverlap
open U1011OriginalSixteenArithmeticProducts
open U1011OriginalSixteenArithmeticEligibility (slot_rpow)
open U1011OriginalFifteenJointNativeRows (joint_coordinates_cube)
open U1011OriginalSixteenJointNearCapCompiler (fallbackTuples)
open U1011AdaptivePrimeError JointNearCapPrimeReserve
open U1011OriginalFifteenNativeGridCells
open U1011OriginalSixteenStaticCellWinner (chosenTag)
open U1011SameRhoFixedCellPolyhedralIntegral (logWeight)
open U11Integral

private theorem coordinate_bounds {N : ℕ} (hN : 1 < N) {E : ℕ × ℕ → Prop} {t : Four}
    (ht : t ∈ jointSelector N E) :
    (∀ i, (417 / 5000 : ℝ) ≤ coordinates N t i ∧ coordinates N t i ≤ 59 / 250) ∧
      ∀ i : Fin 4, (1 : Fin 4) ≤ i → coordinates N t i ≤ 19 / 125 := by
  have hc := mem_logPrimeBox.mp (joint_coordinates_cube hN ht)
  refine ⟨fun i => ⟨?_, ?_⟩, ?_⟩
  · simpa [U1011OriginalFifteenNativeGridCells.lower, Rat.cast_div] using (hc i).1
  · simpa [U1011OriginalFifteenNativeGridCells.upper, Rat.cast_div] using (hc i).2.le
  · intro i hi
    have hslot : (slots t i : ℝ) ≤ t.2.1 := by
      change (slots t i : ℝ) ≤ (slots t 1 : ℝ)
      exact_mod_cast (slots_strictAnti ht).antitone hi
    have hb := hslot.trans (joint_band_and_mask ht).2.1.le
    rw [← slot_rpow hN ht i] at hb
    exact (Real.rpow_le_rpow_left_iff (by exact_mod_cast hN)).mp hb

private theorem cofactor_geometry {N : ℕ} (hN : 1 < N) {E : ℕ × ℕ → Prop} {t : Four}
    (ht : t ∈ jointSelector N E) :
    let B := (fullPrefix t : ℝ)
    let z := (t.1.2 : ℝ)
    let X := (N : ℝ) / B
    let v := coordinates N t
    1 ≤ B ∧ 1 < z ∧ z ≤ X ∧ X ≤ N ∧ (N : ℝ) ^ (417 / 5000 : ℝ) ≤ z ∧
      Real.log z = v 2 * Real.log N ∧
      Real.log X / Real.log z = (1 - (v 0 + v 1 + v 2 + v 3)) / v 2 ∧
      2 ≤ Real.log X / Real.log z := by
  intro B z X v
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  have hNp := zero_lt_one.trans hNr
  have hlog := Real.log_pos hNr
  have hB : 1 ≤ B := by
    have : 0 < fullPrefix t := Finset.prod_pos (fun i _ => (slots_prime ht i).pos)
    change (1 : ℝ) ≤ (fullPrefix t : ℝ)
    exact_mod_cast (Nat.succ_le_of_lt this)
  have hz : 1 < z := by
    change (1 : ℝ) < (slots t 2 : ℝ)
    exact_mod_cast (slots_prime ht 2).one_lt
  have hp := coordinate_bounds hN ht
  have hv : 0 < v 2 := lt_of_lt_of_le (by norm_num) (hp.1 2).1
  have hzp : 0 < z := zero_lt_one.trans hz
  have hBp : 0 < B := zero_lt_one.trans_le hB
  have hXp : 0 < X := div_pos hNp hBp
  have hlogB : Real.log B = (v 0 + v 1 + v 2 + v 3) * Real.log N := by
    have hl := subproduct_log ht (Finset.univ : Finset (Fin 4))
    rw [Fin.sum_univ_four] at hl
    exact (div_eq_iff hlog.ne').mp hl
  have hlogz : Real.log z = v 2 * Real.log N := by
    change Real.log z = (Real.log z / Real.log N) * Real.log N
    field_simp
  have hratio : Real.log X / Real.log z = (1 - (v 0 + v 1 + v 2 + v 3)) / v 2 := by
    change Real.log ((N : ℝ) / B) / Real.log z = _
    rw [Real.log_div hNp.ne' hBp.ne', hlogB, hlogz]
    field_simp [hlog.ne', hv.ne']
  have hh : 2 ≤ Real.log X / Real.log z := by
    rw [hratio, le_div_iff₀ hv]
    linarith only [(hp.1 0).2, hp.2 1 (by decide), hp.2 2 (by decide), hp.2 3 (by decide)]
  refine ⟨hB, hz, ?_, div_le_self hNp.le hB, ?_, hlogz, hratio, hh⟩
  · apply (Real.log_le_log_iff hzp hXp).mp
    have hm := (le_div_iff₀ (Real.log_pos hz)).mp hh
    linarith only [hm, Real.log_pos hz]
  · change (N : ℝ) ^ (417 / 5000 : ℝ) ≤ (slots t 2 : ℝ)
    rw [← slot_rpow hN ht]
    exact Real.rpow_le_rpow_of_exponent_le hNr.le (hp.1 2).1

private theorem eventually_prefix_mass_le (n : ℕ) (E : ℕ × ℕ → Prop) :
    ∀ᶠ N : ℕ in atTop, (∑ t ∈ fallbackTuples n N E, 1 / (Nat.totient (fullPrefix t) : ℝ)) ≤
      originalCubeMassBound := by
  filter_upwards [eventually_originalCube_mass_bounded, eventually_ge_atTop (2 : ℕ)] with N hbox hN
  exact OriginalJointPresievedNativeReduction.prefixMass_le_originalCube (by omega) E
    (fallback_subset_joint n N E) hbox

/-- The uniform Buchstab bound applies to the actual cofactor count including
the unit, since the entire original joint source has argument at least two. -/
private theorem eventually_cofactor_bound (tau : ℝ) (htau : 0 < tau) :
    ∀ᶠ N : ℕ in atTop, ∀ (E : ℕ × ℕ → Prop) (t : Four), t ∈ jointSelector N E →
      Real.log (N : ℝ) / N * ((cofactors N t).card : ℝ) ≤
        (switchedKernel 1 buchstab (coordinates N t) + tau / (417 / 5000)) /
          (Nat.totient (fullPrefix t) : ℝ) := by
  obtain ⟨Z, _, hrough⟩ := roughCount_uniform_buchstab (u₀ := 2) (by norm_num) htau
  have hlarge := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 417 / 5000)).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop Z)
  filter_upwards [hlarge, eventually_ge_atTop (2 : ℕ)] with N hlarge hN
  intro E t ht
  let B := (fullPrefix t : ℝ)
  let z := (t.1.2 : ℝ)
  let X := (N : ℝ) / B
  let v := coordinates N t
  let u := Real.log X / Real.log z
  have hN1 : 1 < N := by omega
  obtain ⟨hB, hz, hzx, hXN, hzN, hlogz, hu, hu2⟩ := cofactor_geometry hN1 ht
  have hNp : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN1)
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  have hlogz0 := Real.log_pos hz
  have hX1 := hz.trans_le hzx
  have hlogX : 0 < Real.log X := Real.log_pos hX1
  have hv := (coordinate_bounds hN1 ht).1 2 |>.1
  have hv0 : 0 < v 2 := lt_of_lt_of_le (by norm_num) hv
  have hu100 : u ≤ 100 := by
    apply (div_le_iff₀ hlogz0).mpr
    rw [hlogz]
    exact (Real.log_le_log (zero_lt_one.trans hX1) hXN).trans <| by
      nlinarith only [mul_nonneg (show 0 ≤ 100 * v 2 - 1 by linarith only [hv]) hlog.le]
  have hZX := (hlarge.trans hzN).trans hzx
  obtain ⟨hM, herr⟩ := hrough X hZX u ⟨hu2, hu100⟩
  rw [NonunitRoughUniform.rpow_inv_log_ratio hz hzx] at herr
  let M := u * buchstab u * X / Real.log X
  have hcount : (roughCount X z : ℝ) ≤ (1 + tau) * M := by
    change 0 < M at hM
    apply (div_le_iff₀ hM).mp
    have hh := (le_abs_self ((roughCount X z : ℝ) / M - 1)).trans herr.le
    linarith only [hh]
  have hω := buchstab_nonneg (show 1 ≤ u by linarith only [hu2])
  have hω1 := buchstab_le_one (show 1 ≤ u by linarith only [hu2])
  have htot : 0 < (Nat.totient (fullPrefix t) : ℝ) := by
    exact_mod_cast (Nat.totient_pos.mpr (Finset.prod_pos (fun i _ => (slots_prime ht i).pos)))
  have hcard : ((cofactors N t).card : ℝ) ≤ roughCount X z :=
    Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
  have hMeq : M = buchstab u * X / Real.log z := by
    have huLog : u * Real.log z = Real.log X := div_mul_cancel₀ _ hlogz0.ne'
    apply (eq_div_iff hlogz0.ne').mpr
    dsimp only [M]
    rw [div_mul_eq_mul_div]
    apply (div_eq_iff hlogX.ne').mpr
    rw [show u * buchstab u * X * Real.log z = (u * Real.log z) * (buchstab u * X) by ring, huLog]
    ring
  calc
    _ ≤ Real.log (N : ℝ) / N * ((1 + tau) * M) :=
      mul_le_mul_of_nonneg_left (hcard.trans hcount) (by positivity)
    _ = ((1 + tau) * buchstab u / v 2) / B := by
      rw [hMeq, hlogz]
      dsimp only [X]
      field_simp [hlog.ne', hv0.ne', hB0.ne', hNp.ne']
      rfl
    _ ≤ ((buchstab u + tau) / v 2) / (Nat.totient (fullPrefix t) : ℝ) := by
      have hh : (1 + tau) * buchstab u ≤ buchstab u + tau := by
        nlinarith only [mul_nonneg htau.le (sub_nonneg.mpr hω1)]
      have htb : (Nat.totient (fullPrefix t) : ℝ) ≤ B :=
        Nat.cast_le.mpr (Nat.totient_le _)
      exact (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hh hv0.le) hB0.le).trans
        (div_le_div_of_nonneg_left (by positivity) htot htb)
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ htot.le
      rw [add_div]
      unfold switchedKernel
      rw [one_mul, ← hu]
      exact add_le_add_right (div_le_div_of_nonneg_left htau.le (by norm_num) hv) _

/-- The original switched integral restricted to the fixed zero-tag cells. -/
def harmonicIntegral (n : ℕ) (K : ℝ) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Grid n => chosenTag (gridBox n j) = 0),
    ((∫ v in cube ∩ (U1011OriginalSixteenU10Geometry.domain10 ∩ cell n j),
      switchedKernel K buchstab v * logWeight v) +
    ∫ v in cube ∩ (originalDomain ∅ ∩ cell n j), switchedKernel K buchstab v * logWeight v)

/-- The actual unsifted zero-tag mass is bounded by its original switched
integral up to any positive reserve, for the unmasked first stage. -/
theorem eventually_unmasked_mass_le_harmonicIntegral (n : ℕ) (K delta : ℝ)
    (hK : 0 < K) (hdelta : 0 < delta) :
    ∀ᶠ N : ℕ in atTop, K * (Real.log (N : ℝ) / N) * mass n N (fun _ => False) ≤
      harmonicIntegral n K + delta := by
  let C := originalCubeMassBound
  have hC : 0 < C := by unfold C originalCubeMassBound; positivity
  let tau := delta * (417 / 5000) / (2 * K * C)
  have htau : 0 < tau := by dsimp [tau]; positivity
  have hl := (U1011SameRhoActualMaskDensityIntegral.tendsto_unmasked_fallback_harmonic n K).eventually
    (eventually_lt_nhds (show harmonicIntegral n K < harmonicIntegral n K + delta / 2 by linarith))
  filter_upwards [hl, eventually_prefix_mass_le n (fun _ => False), eventually_cofactor_bound tau htau]
    with N hlim hprefix hrough
  let S := fallbackTuples n N (fun _ => False)
  have hk (t : Four) : K * switchedKernel 1 buchstab (coordinates N t) =
      switchedKernel K buchstab (coordinates N t) := by
    unfold switchedKernel
    ring
  have hs : (∑ t ∈ S, (K * (Real.log (N : ℝ) / N)) * ((cofactors N t).card : ℝ)) ≤
      ∑ t ∈ S, (switchedKernel K buchstab (coordinates N t) / (Nat.totient (fullPrefix t) : ℝ) +
        (K * (tau / (417 / 5000))) * (1 / (Nat.totient (fullPrefix t) : ℝ))) := by
    apply Finset.sum_le_sum
    intro t ht
    rw [mul_assoc K, ← hk t]
    refine (mul_le_mul_of_nonneg_left
      (hrough (fun _ => False) t (fallback_subset_joint n N (fun _ => False) ht)) hK.le).trans_eq ?_
    ring
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hs
  have he : K * (tau / (417 / 5000)) * C = delta / 2 := by
    dsimp only [tau]
    field_simp [hK.ne', hC.ne']
  have hpay := mul_le_mul_of_nonneg_left hprefix (show 0 ≤ K * (tau / (417 / 5000)) by positivity)
  change _ ≤ K * (tau / (417 / 5000)) * C at hpay
  rw [he] at hpay
  change K * (Real.log (N : ℝ) / N) * (∑ t ∈ S, ((cofactors N t).card : ℝ)) ≤ _
  change (∑ t ∈ S, switchedKernel K buchstab (coordinates N t) / (Nat.totient (fullPrefix t) : ℝ)) < _ at hlim
  change (K * (tau / (417 / 5000))) * (∑ t ∈ S, 1 / (Nat.totient (fullPrefix t) : ℝ)) ≤ _ at hpay
  linarith only [hs, hpay, hlim]

set_option maxHeartbeats 600000 in
/-- The S1 switched count consumes the compact physical density and the
signed PP of exactly the zero-tag receiver on that same coefficient. -/
theorem eventually_unmasked_count_le_harmonicIntegral {e h precision : ℝ} {m : ℕ}
    (he : e ≤ 1 / 384) (hp : 0 < precision) (hreserve : precision ≤ 2 * e)
    (n : ℕ) (K delta : ℝ) (hK : 0 < K) (hdelta : 0 < delta) :
    let policy := fun N => actualExtendedThirdCompactUpperPolicy e h m N false
    let Q := attachedUpperModuli 1 thirdPrefixRho precision policy id
    let rho := attachedUpperCoefficient 1 thirdPrefixRho precision policy id
    (∀ᶠ N : ℕ in atTop, Even N → physicalDensitySum (Q N) (rho N) ≤
      K * (singularSeries N / Real.log (N : ℝ))) →
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, Even N →
      |signedAP n N (fun _ => False) (Q N) (rho N)| ≤ C * (N : ℝ) / Real.log (N : ℝ) ^ 3) →
    ∀ᶠ N : ℕ in atTop, Even N →
      (∑ t ∈ fallbackTuples n N (fun _ => False), U11Adaptive.weight N t) ≤
        (harmonicIntegral n K + delta) * singularNormalization N := by
  intro policy Q rho hdensity hpp
  let d := delta / 3
  have hd : 0 < d := by positivity
  obtain ⟨C, _, hpp⟩ := hpp
  have ha := eventually_count_le_compact_upper (h := h) (m := m) he hp hreserve n (fun _ => False) d hd
  have hm := eventually_unmasked_mass_le_harmonicIntegral n K d hK hd
  have hpay := p5z_eventually_logCube_le_singularNormalization C d hd
  filter_upwards [ha, hm, hdensity, hpp, hpay, eventually_ge_atTop (2 : ℕ)] with N ha hm hden hpp hpay hN
  intro hEven
  have hNp : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hSN : 0 ≤ singularNormalization N := by
    unfold singularNormalization
    exact div_nonneg (mul_nonneg (singularSeries_pos N).le hNp.le) (sq_nonneg _)
  let M := mass n N (fun _ => False)
  have hM : 0 ≤ M :=
    Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have hm' := mul_le_mul_of_nonneg_right hm hSN
  change K * (Real.log (N : ℝ) / N) * M * singularNormalization N ≤ _ at hm'
  have heq : K * (Real.log (N : ℝ) / N) * M * singularNormalization N =
      M * (K * (singularSeries N / Real.log (N : ℝ))) := by
    unfold singularNormalization
    field_simp [hNp.ne', hlog.ne']
  rw [heq] at hm'
  have hmain := (mul_le_mul_of_nonneg_left (hden hEven) hM).trans hm'
  have hpp' := (le_abs_self _).trans ((hpp hEven).trans hpay)
  have hb := ha hEven
  dsimp only [M] at hmain
  change _ ≤ (mass n N (fun _ => False)) * physicalDensitySum (Q N) (rho N) +
    signedAP n N (fun _ => False) (Q N) (rho N) + d * singularNormalization N at hb
  calc
    _ ≤ _ := hb
    _ ≤ ((harmonicIntegral n K + d) * singularNormalization N + d * singularNormalization N) +
        d * singularNormalization N := add_le_add_left (add_le_add hmain hpp') _
    _ = _ := by dsimp only [d]; ring

end

end ImbalancedChen.P5Z.U1011OriginalFallback
