import ImbalancedChen.P5ZU1011OriginalSixteenJointNearCapCompiler
import ImbalancedChen.P5ZU1011StaticNativeTopFourExtension
import ImbalancedChen.P2EnhancedTwentyOneSourceComparison
import ImbalancedChen.P2EnhancedSingletonCommonBetaWindows
import ImbalancedChen.P2EnhancedSingletonCommonBetaShort
import ImbalancedChen.P5ZU1011OriginalSixteenNativeHarmonic
import ImbalancedChen.P5U6ManuscriptPositiveBase
import ImbalancedChen.P5zElevenErrorTransport

/-! The original four-prefix short-seed rows at one physical level per cell. -/

namespace ImbalancedChen.P5Z.U1011OriginalSameQSeed

noncomputable section

open Finset Filter U11Integral Wu2008DoubleSieve
open scoped Classical BigOperators
open U1011OriginalFifteenNativeGridCells
open U1011OriginalSixteenArithmeticProducts
open U1011OriginalSixteenInteriorArithmetic (actual_residual_level)
open U1011OriginalSixteenArithmeticEligibility (slot_rpow)
open U1011OriginalFifteenJointNativeRows (joint_coordinates_cube)
open U1011OriginalSixteenPolicyBank U1011OriginalSixteenPolicyBank.BoxCertificates
open U1011OriginalSixteenStaticCellWinner (chosenTag corner corner_mem_region)
open U1011OriginalSixteenStaticNativeCompiler (boxPolicy boxPolicy_certificate ownerBox selectedPolicy)
open U1011OriginalSixteenNearCapBoxProfiles
open U1011OriginalSixteenJointNearCapCompiler (ordinaryTuples compiled_legality rowZ rowD)
open P5U1011JointOverlap (joint_carrier_order)
open P2EnhancedTwentyOneSameQWeighted (cutoff Phi Theta weightedQuotient)
open P5U6CausalLevelGeometry (sieveCount_le_nativeUpper nativeUpperDensity_bound nativeUpperRemainder)
open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418
open MathlibNt.SieveTheory.LiuWeight (panModulusCutoff)
open P2EnhancedSingletonSignedAP (singletonRetainEven singletonCommonBetaRemainder
  exists_singleton_common_beta_log_child_lower common_beta_short_marked_singleton_log_saving_on_windows
  singleton_common_beta_modulus_lt)
open P2EnhancedNegativeSingletonBase (negative_singleton_native_window_lower)
open P2EnhancedSingletonBaseIntegral (singletonBase)
open P2EnhancedSingletonNativeLower (atomTheta)

private theorem quotient_le_sourceCount (N b : ℕ) (z : ℝ) :
    ((chenSiftedQuotientPrimeSource N b z).card : ℝ) ≤ (sourceSieveCount N b (b * N) z : ℝ) := by
  rw [chenSiftedQuotientPrimeSource_card]
  have hsub : (chenAdditivePrimeCarrier N).filter (fun P => ChenQuotient b z (N - P)) ⊆
      sourceSieveCarrier N b (b * N) z := by
    intro P hP
    obtain ⟨hP, hb, hrough⟩ := Finset.mem_filter.mp hP
    obtain ⟨hPN, hp, _⟩ := mem_chenAdditivePrimeCarrier.mp hP
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr (by omega), hp, hb, ?_⟩
    intro q hq hqcop hqz hqd
    rw [← Nat.mul_div_cancel' hb] at hqd
    have hqb : ¬ q ∣ b := fun h => (hq.coprime_iff_not_dvd.mp hqcop) (dvd_mul_of_dvd_left h N)
    exact (not_le_of_gt hqz) (hrough q hq ((hq.dvd_mul.mp hqd).resolve_left hqb))
  unfold sourceSieveCount
  exact_mod_cast (Finset.card_le_card hsub)

private theorem prefix_injOn_joint {N : ℕ} {E : ℕ × ℕ → Prop} :
    Set.InjOn fullPrefix (P5U1011JointOverlap.jointSelector N E : Set Four) := by
  intro t ht u hu h
  have ht' : t ∈ P5U1011JointOverlap.jointSelector N E := ht
  have hu' : u ∈ P5U1011JointOverlap.jointSelector N E := hu
  have h1 : SmallPrimeSupportedAt (1 : ℝ) 1 := by simp [SmallPrimeSupportedAt]
  have htpos := (slots_prime ht' 3).one_lt
  have hupos := (slots_prime hu' 3).one_lt
  have htZ : (1 : ℝ) ≤ (t.1.1 : ℝ) := by exact_mod_cast htpos.le
  have huZ : (1 : ℝ) ≤ (u.1.1 : ℝ) := by exact_mod_cast hupos.le
  exact (U1011StaticNativeTopFourExtension.actual_native_tuple_divisor_unique ht' hu' h1 h1 htZ huZ
    (by simpa only [mul_one] using h)).1

private theorem joint_slot_floor {N : ℕ} (hN : 1 < N) {E : ℕ × ℕ → Prop} {t : Four}
    (ht : t ∈ P5U1011JointOverlap.jointSelector N E) (i : Fin 4) :
    (N : ℝ) ^ (417 / 5000 : ℝ) ≤ (slots t i : ℝ) := by
  have hi := (mem_logPrimeBox.mp (joint_coordinates_cube hN ht)) i
  rw [← slot_rpow hN ht]
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN.le)
  simpa [lower, Rat.cast_div] using hi.1

private theorem cell_level_bounds {n : ℕ} {eta : ℚ} (heta : 0 < eta) (j : Grid n)
    (hordinary : chosenTag (gridBox n j) ≠ 0) :
    let B := gridBox n j
    let p := boxPolicy B
    let level := (nu p B eta : ℝ) - 20 * (delta p B eta : ℝ)
    (417 / 5000 : ℝ) ≤ (physicalResidual p B eta : ℝ) ∧ level < 153 / 256 := by
  intro B p level
  have hc := (boxPolicy_certificate B hordinary).2
  have hBvalid : B.Valid := gridBox_valid n j
  have hpar := rational_parameters p B eta hBvalid (gridBox_lower_positive n j 3) hc heta
  have hδ : 0 < (delta p B eta : ℝ) := Rat.cast_pos.mpr hpar.2.2.1
  have ha0 : (0 : ℝ) ≤ 417 / 5000 := by norm_num
  have hfloor (i : Fin 4) : (417 / 5000 : ℝ) ≤ (B.lo i : ℝ) := by
    change (417 / 5000 : ℝ) ≤ ((gridBox n j).lo i : ℝ)
    rw [cast_grid_lo]
    unfold logPrimeMeshLo logPrimeMeshPoint logPrimeMeshStep
    have ha : (lower : ℝ) = 417 / 5000 := by norm_num [lower, Rat.cast_div]
    rw [← ha]
    have hw : 0 ≤ (upper : ℝ) - (lower : ℝ) := by norm_num [upper, lower]
    have hi : 0 ≤ (j i : ℕ) := Nat.zero_le _
    exact le_add_of_nonneg_right (mul_nonneg (by exact_mod_cast hi) (div_nonneg hw (by positivity)))
  have hR : (417 / 5000 : ℝ) ≤ (physicalResidual p B eta : ℝ) := by
    have hg := fullUpper_le_G p B 3
    rw [lastUpper_eq_Tplus] at hg
    have hh : Tplus B + B.lo 3 ≤ G p B :=
      (add_le_add_right (hBvalid 3) (Tplus B)).trans hg
    have hb := NearCapRationalParameters.residual_lower (G p B) (capLower p B) eta (Tplus B) (B.lo 3) hh
    change B.lo 3 + 44 * delta p B eta ≤ physicalResidual p B eta at hb
    have hbR : (B.lo 3 : ℝ) + 44 * (delta p B eta : ℝ) ≤ (physicalResidual p B eta : ℝ) := by
      exact_mod_cast hb
    linarith only [hbR, hfloor 3, hδ]
  have hlevel : level < 153 / 256 := by
    have hpc : (nu p B eta : ℝ) < (capLower p B : ℝ) := Rat.cast_lt.mpr hpar.2.1
    have hco := (cap_bounds p B (corner_mem_region B hBvalid)).1
    have hcorner (i : Fin 4) : 0 ≤ corner B i := ha0.trans (hfloor i)
    have hcap : cap p (corner B) ≤ 153 / 256 := by
      unfold cap
      split_ifs with hp
      · by_cases hs : selectedMass p (corner B) ≤ (25 / 128 : ℝ)
        · exact (min_le_left _ _).trans (by linarith only [hs])
        · exact (min_le_right _ _).trans (by linarith only [le_of_not_ge hs])
      · linarith only [hcorner 2]
    change (nu p B eta : ℝ) - 20 * (delta p B eta : ℝ) < 153 / 256
    linarith only [hpc, hco, hcap, hδ]
  exact ⟨hR, hlevel⟩

private theorem cell_row_bounds {n N : ℕ} (hN : 1 < N) (E : ℕ × ℕ → Prop)
    {eta : ℚ} (heta : 0 < eta) (j : Grid n) {t : Four}
    (ht : t ∈ (ordinaryTuples n N E).filter (fun u => coordinates N u ∈ cell n j)) :
    let B := gridBox n j
    let p := boxPolicy B
    let level := (nu p B eta : ℝ) - 20 * (delta p B eta : ℝ)
    let Q := (N : ℝ) ^ level
    (417 / 5000 : ℝ) ≤ (physicalResidual p B eta : ℝ) →
    level - (∑ i : Fin 4, (B.lo i : ℝ)) ≤ (11 / 5 : ℝ) * (cutoffExponent p B eta : ℝ) →
    (N : ℝ) ^ (417 / 5000 : ℝ) ≤ Q / (fullPrefix t : ℝ) ∧
      rowZ p B eta N ≤ (t.1.1 : ℝ) ∧ cutoff Q (fullPrefix t) (11 / 5) ≤ rowZ p B eta N := by
  intro B p level Q hprofile hshort
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN
  have hNp := zero_lt_one.trans hN1
  obtain ⟨htord, hj⟩ := Finset.mem_filter.mp ht
  have hs := (Finset.mem_filter.mp htord).1
  have ho : ownerBox n N t = B := by unfold ownerBox; rw [owner_eq_of_mem n hj]
  have hp : selectedPolicy n N t = p := congrArg boxPolicy ho
  have hB := cell_subset_closed_box n j hj
  have hZ := (compiled_legality hN heta htord).2.2.1
  change rowZ (selectedPolicy n N t) (ownerBox n N t) eta N ≤ (t.1.1 : ℝ) at hZ
  rw [ho, hp] at hZ
  let T := U11SelectedLargest.prefixSum (coordinates N t)
  have hsum : T = ∑ i : Fin 4, coordinates N t i := by simp [T, U11SelectedLargest.prefixSum, Fin.sum_univ_four]
  have hupper : T ≤ (Tplus B : ℝ) := by
    rw [hsum, Tplus_eq_sum, Rat.cast_sum]
    exact Finset.sum_le_sum (fun i _ => hB.2 i)
  have hlower : (∑ i : Fin 4, (B.lo i : ℝ)) ≤ T := by
    rw [hsum]
    exact Finset.sum_le_sum (fun i _ => hB.1 i)
  have hres : Q / (fullPrefix t : ℝ) = (N : ℝ) ^ (level - T) := by
    exact (actual_residual_level hN hs level).symm
  refine ⟨?_, hZ, ?_⟩
  · rw [hres]
    apply Real.rpow_le_rpow_of_exponent_le hN1.le
    simp only [physicalResidual, Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat] at hprofile
    linarith only [hprofile, hupper, show level = (nu p B eta : ℝ) - 20 * (delta p B eta : ℝ) from rfl]
  · unfold cutoff rowZ
    rw [hres, ← Real.rpow_mul hNp.le]
    apply Real.rpow_le_rpow_of_exponent_le hN1.le
    linarith only [hlower, hshort]

/-- At a fixed ordinary cell whose worst residual admits the short cutoff,
all actual rows share one total level. Both elementary losses are paid at
the same normalization as the 21-term count. -/
theorem eventually_cell_short_seed {n : ℕ} (E : ℕ × ℕ → Prop)
    {eta : ℚ} (heta : 0 < eta) (j : Grid n) (hordinary : chosenTag (gridBox n j) ≠ 0)
    (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    let B := gridBox n j
    let p := boxPolicy B
    let level := (nu p B eta : ℝ) - 20 * (delta p B eta : ℝ)
    level - (∑ i : Fin 4, (B.lo i : ℝ)) ≤ (11 / 5 : ℝ) * (cutoffExponent p B eta : ℝ) →
    ∀ᶠ N : ℕ in atTop, Even N →
    let Q := (N : ℝ) ^ level
    let S := (ordinaryTuples n N E).filter (fun t => coordinates N t ∈ cell n j)
    let D := S.image fullPrefix
    5 * (∑ t ∈ S, U11Adaptive.weight N t) ≤
      weightedQuotient N Q D (fun _ => 1) + epsilon * Theta N Q D (fun _ => 1) := by
  intro B p level hshort
  let a : ℝ := 417 / 5000
  obtain ⟨N₀, hN₀, hpay⟩ := P2EnhancedTwentyOneSourceComparison.twentyOne_source_comparison
    (eta := a / (227 / 50)) (by norm_num [a]) hepsilon
  have ⟨hprofile, hlevel⟩ := cell_level_bounds heta j hordinary
  have ha0 : 0 ≤ a := by norm_num [a]
  filter_upwards [eventually_ge_atTop N₀] with N hNT
  intro hEven Q S D
  have hN : 1 < N := by omega
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN
  have hNp := zero_lt_one.trans hN1
  have hcell (t : Four) (ht : t ∈ S) :
      1 < Q / (fullPrefix t : ℝ) ∧ cutoff Q (fullPrefix t) (11 / 5) ≤ (t.1.2 : ℝ) ∧
        (N : ℝ) ^ (a / (227 / 50)) ≤ cutoff Q (fullPrefix t) (227 / 50) := by
    obtain ⟨hRa, hZ, hshortCut⟩ := cell_row_bounds hN E heta j ht hprofile hshort
    have hR := (Real.one_lt_rpow hN1 (by norm_num [a] : 0 < a)).trans_le hRa
    have hs := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
    refine ⟨hR, hshortCut.trans (hZ.trans (by exact_mod_cast (joint_carrier_order hs).2.2.2.2.1.le)), ?_⟩
    calc
      _ = ((N : ℝ) ^ a) ^ (1 / (227 / 50) : ℝ) := by
        rw [← Real.rpow_mul hNp.le, div_eq_mul_inv, one_div]
      _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg hNp.le a) hRa (by norm_num)
  have hpoint (t : Four) (ht : t ∈ S) : U11Adaptive.weight N t ≤
      (sourceSieveCount N (fullPrefix t) (fullPrefix t * N) (cutoff Q (fullPrefix t) (11 / 5)) : ℝ) := by
    change ((chenSiftedQuotientPrimeSource N (P5U10OriginalMean.multiplier t) (t.1.2 : ℝ)).card : ℝ) ≤ _
    rw [← fullPrefix_eq_multiplier]
    refine le_trans ?_ (quotient_le_sourceCount N (fullPrefix t) _)
    exact Nat.cast_le.mpr (Finset.card_le_card
      (U11LoweredRosser.siftedSource_subset_lowered N (fullPrefix t) _ _ (hcell t ht).2.1))
  have huniq : Set.InjOn fullPrefix (S : Set Four) :=
    prefix_injOn_joint.mono (fun _ ht => (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1)
  have hsum : (∑ t ∈ S,
      (sourceSieveCount N (fullPrefix t) (fullPrefix t * N) (cutoff Q (fullPrefix t) (11 / 5)) : ℝ)) =
        Phi N Q D (fun _ => 1) (11 / 5) := by
    let f (b : ℕ) := (sourceSieveCount N b (b * N) (cutoff Q b (11 / 5)) : ℝ)
    change (∑ t ∈ S, f (fullPrefix t)) = ∑ b ∈ S.image fullPrefix, (1 : ℝ) * f b
    simp only [one_mul, Finset.sum_image huniq]
  have hPhi : (∑ t ∈ S, U11Adaptive.weight N t) ≤ Phi N Q D (fun _ => 1) (11 / 5) := by
    rw [← hsum]
    exact Finset.sum_le_sum (fun t ht => hpoint t ht)
  apply (mul_le_mul_of_nonneg_left hPhi (by norm_num)).trans
  apply hpay N hNT hEven Q D (fun _ => 1)
  · exact (Real.rpow_le_rpow_of_exponent_le hN1.le (hlevel.le.trans (by norm_num))).trans_eq (Real.rpow_one _)
  · intro b hb
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hb
    have hs := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
    exact Finset.prod_pos (fun i _ => (slots_prime hs i).pos)
  · exact fun _ _ => zero_le_one
  · intro b hb
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hb
    exact (hcell t ht).1
  · intro b hb q hq
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hb
    have hs := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
    obtain ⟨hqP, hqd, _⟩ := Nat.mem_primeFactors.mp hq
    change q ∣ ∏ i : Fin 4, slots t i at hqd
    obtain ⟨i, _, hqi⟩ := ((Nat.prime_iff.mp hqP).dvd_finsetProd_iff (slots t)).mp hqd
    have heq := (Nat.prime_dvd_prime_iff_eq hqP (slots_prime hs i)).mp hqi
    rw [heq]
    exact (Real.rpow_le_rpow_of_exponent_le hN1.le
      (div_le_self ha0 (by norm_num : (1 : ℝ) ≤ 227 / 50))).trans (joint_slot_floor hN hs i)
  · intro b hb
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hb
    exact (hcell t ht).2.2

/-- The two original positive counts in Γ1 use the same residual level. -/
def gammaOne (N : ℕ) (Q : ℝ) (D : Finset ℕ) : ℝ :=
  ∑ b ∈ D, (4 * (sourceSieveCount N b (b * N) (cutoff Q b (227 / 50)) : ℝ) +
    (sourceSieveCount N b (b * N) (cutoff Q b (353 / 100)) : ℝ))

/-- The signed AP sum over the actual coefficients used in Γ1. -/
def gammaOneAP (N : ℕ) (Q : ℝ) (D : Finset ℕ) : ℝ :=
  ∑ b ∈ D, (4 * nativeUpperRemainder N b ⌈cutoff Q b (227 / 50)⌉₊
    (cutoff Q b (227 / 50)) (Q / b) +
    nativeUpperRemainder N b ⌈cutoff Q b (353 / 100)⌉₊ (cutoff Q b (353 / 100)) (Q / b))

/-- The actual F086 Γ1 mean pays the original two native upper densities
on the one cell level. The remainder uses the corresponding signed
coefficients on the full physical modulus. -/
theorem eventually_cell_gammaOne {n : ℕ} (E : ℕ × ℕ → Prop)
    {eta : ℚ} (heta : 0 < eta) (j : Grid n) (hordinary : chosenTag (gridBox n j) ≠ 0)
    (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    let B := gridBox n j
    let p := boxPolicy B
    let level := (nu p B eta : ℝ) - 20 * (delta p B eta : ℝ)
    level - (∑ i : Fin 4, (B.lo i : ℝ)) ≤ (11 / 5 : ℝ) * (cutoffExponent p B eta : ℝ) →
    ∀ᶠ N : ℕ in atTop, Even N →
    let Q := (N : ℝ) ^ level
    let S := (ordinaryTuples n N E).filter (fun t => coordinates N t ∈ cell n j)
    let D := S.image fullPrefix
    gammaOne N Q D ≤
      (4 * wuUpperCoefficient (227 / 50) + wuUpperCoefficient (353 / 100) + epsilon) *
        Theta N Q D (fun _ => 1) + gammaOneAP N Q D := by
  intro B p level hshort
  let a : ℝ := 417 / 5000
  have ha : 0 < a := by norm_num [a]
  obtain ⟨T, _, hden⟩ := nativeUpperDensity_bound (eta := a / (227 / 50))
    (by positivity) (show 0 < epsilon / 5 by positivity)
  have ⟨hprofile, hlevel⟩ := cell_level_bounds heta j hordinary
  filter_upwards [eventually_ge_atTop (max 4 T)] with N hNT
  intro hEven Q S D
  have hN4 := (le_max_left 4 T).trans hNT
  have hN : 1 < N := by omega
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  have hQN : Q ≤ (N : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hNr.le (hlevel.le.trans (by norm_num))).trans_eq (Real.rpow_one _)
  have hLi : 0 ≤ logarithmicIntegral N :=
    (show 0 ≤ (N : ℝ) / (2 * Real.log (N : ℝ)) from by positivity).trans (box_trueLi_lower hN4)
  let mass (b : ℕ) := 4 * logarithmicIntegral N * wuSingularSeries (b * N) /
    ((Nat.totient b : ℝ) * Real.log (Q / b))
  have hrow (b : ℕ) (hb : b ∈ D) (s : ℝ) (hs₁ : (353 / 100 : ℝ) ≤ s) (hs₂ : s ≤ 227 / 50) :
      (sourceSieveCount N b (b * N) (cutoff Q b s) : ℝ) ≤
        (wuUpperCoefficient s + epsilon / 5) * mass b +
          nativeUpperRemainder N b ⌈cutoff Q b s⌉₊ (cutoff Q b s) (Q / b) := by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hb
    have hsupp := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
    let b := fullPrefix t
    let R : ℝ := Q / b
    let z : ℝ := cutoff Q b s
    have ⟨hRa, _, _⟩ := cell_row_bounds hN E heta j ht hprofile hshort
    have hR : 1 < R := (Real.one_lt_rpow hNr ha).trans_le hRa
    have hb : 0 < b := Finset.prod_pos (fun i _ => (slots_prime hsupp i).pos)
    have hbR : (0 : ℝ) < b := Nat.cast_pos.mpr hb
    have hbN : b ≤ N := by
      have hh : (b : ℝ) < Q := by simpa only [one_mul] using (lt_div_iff₀ hbR).mp hR
      exact_mod_cast hh.le.trans hQN
    have hRN : R ≤ (N : ℝ) := P2EnhancedCollisionThetaPayment.residual_level_le_N hb hQN
    have hs : 0 < s := by linarith only [hs₁]
    have hz : (N : ℝ) ^ (a / (227 / 50)) ≤ z := by
      change _ ≤ R ^ (1 / s)
      have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
      calc
        _ = ((N : ℝ) ^ a) ^ (1 / (227 / 50) : ℝ) := by
          rw [← Real.rpow_mul hN0, div_eq_mul_inv, one_div]
        _ ≤ R ^ (1 / (227 / 50) : ℝ) := Real.rpow_le_rpow (Real.rpow_nonneg hN0 a) hRa (by norm_num)
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hR.le (one_div_le_one_div_of_le hs hs₂)
    have hzR : z ≤ R := by
      apply Real.rpow_le_self_of_one_le hR.le
      exact (div_le_one hs).mpr (by linarith only [hs₁])
    have hsRatio : s = Real.log R / Real.log z := by
      change s = Real.log R / Real.log (R ^ (1 / s))
      rw [Real.log_rpow (zero_lt_one.trans hR)]
      field_simp [hs.ne', (Real.log_pos hR).ne']
    have hdensity := hden N b ⌈z⌉₊ ((le_max_right 4 T).trans hNT) hEven hb hbN z R s
      hz (Nat.le_ceil _) hR hRN hsRatio (by linarith only [hs₁]) (by linarith only [hs₂])
    change (sourceSieveCount N b (b * N) z : ℝ) ≤ _
    have hsource : sourceSieveCount N b (b * N) z = sieveCount N b (b * N) z := by
      unfold sourceSieveCount sieveCount
      rw [sourceSieveCarrier_of_dvd_modulus N (dvd_mul_right b N)]
    rw [hsource]
    calc
      _ ≤ logarithmicIntegral N / (Nat.totient b : ℝ) *
          actualSmallRosserPlusDensity (b * N) ⌈z⌉₊ z R + nativeUpperRemainder N b ⌈z⌉₊ z R :=
        sieveCount_le_nativeUpper N b ⌈z⌉₊ (Nat.le_ceil _) hR hzR
      _ ≤ logarithmicIntegral N / (Nat.totient b : ℝ) *
          ((wuUpperCoefficient s + epsilon / 5) * (4 * wuSingularSeries (b * N) / Real.log R)) +
          nativeUpperRemainder N b ⌈z⌉₊ z R :=
        add_le_add (mul_le_mul_of_nonneg_left hdensity (div_nonneg hLi (Nat.cast_nonneg _))) le_rfl
      _ = _ := by
        change _ = (wuUpperCoefficient s + epsilon / 5) * mass b + nativeUpperRemainder N b ⌈z⌉₊ z R
        simp only [mass, R, div_eq_mul_inv, mul_inv_rev]
        ring
  let c := 4 * wuUpperCoefficient (227 / 50) + wuUpperCoefficient (353 / 100) + epsilon
  have hbnd (b : ℕ) (hb : b ∈ D) :
      4 * (sourceSieveCount N b (b * N) (cutoff Q b (227 / 50)) : ℝ) +
        (sourceSieveCount N b (b * N) (cutoff Q b (353 / 100)) : ℝ) ≤
      c * mass b + (4 * nativeUpperRemainder N b ⌈cutoff Q b (227 / 50)⌉₊
        (cutoff Q b (227 / 50)) (Q / b) +
        nativeUpperRemainder N b ⌈cutoff Q b (353 / 100)⌉₊ (cutoff Q b (353 / 100)) (Q / b)) := by
    dsimp only [c]
    linarith only [hrow b hb (227 / 50) (by norm_num) le_rfl,
      hrow b hb (353 / 100) le_rfl (by norm_num)]
  have hmass : (∑ b ∈ D, mass b) = Theta N Q D (fun _ => 1) := by
    unfold Theta
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun b _ => by simp only [mass, one_mul]; ring)
  have hsum := Finset.sum_le_sum (s := D) hbnd
  simpa only [gammaOne, gammaOneAP, Finset.sum_add_distrib, ← Finset.mul_sum, hmass, c] using hsum

private def gammaOneAPPart (N : ℕ) (Q : ℝ) (D : Finset ℕ) (s : ℝ)
    (keep : ℕ → Prop) [DecidablePred keep] : ℝ :=
  ∑ b ∈ D, ∑ k ∈ actualSmallRosserSupport (b * N) ⌈cutoff Q b s⌉₊ (cutoff Q b s),
    if keep (b * k) then
      actualSmallRosserPlus (b * N) ⌈cutoff Q b s⌉₊ (cutoff Q b s) (Q / b) k * primeAPError N (b * k) N
    else 0

/-- The remaining Γ1 error keeps the original signs above the full-modulus
classical distribution cutoff. -/
def gammaOneLongAP (N : ℕ) (Q : ℝ) (D : Finset ℕ) (B : ℝ) : ℝ :=
  4 * gammaOneAPPart N Q D (227 / 50) (fun m => panModulusCutoff N B < m) +
    gammaOneAPPart N Q D (353 / 100) (fun m => panModulusCutoff N B < m)

/-- The active Γ1 native atoms retain the original strict full-modulus
cap. The claim is for either of the actual cutoffs and uses its own
residual Rosser coefficient. -/
theorem cell_gammaOne_native_scope {n N : ℕ} (hN : 1 < N) {E : ℕ × ℕ → Prop}
    {eta : ℚ} (heta : 0 < eta) (j : Grid n) (hordinary : chosenTag (gridBox n j) ≠ 0)
    {t : Four} (ht : t ∈ (ordinaryTuples n N E).filter (fun u => coordinates N u ∈ cell n j))
    (s : ℝ) {k : ℕ} :
    let B := gridBox n j
    let p := boxPolicy B
    let level := (nu p B eta : ℝ) - 20 * (delta p B eta : ℝ)
    let Q := (N : ℝ) ^ level
    let b := fullPrefix t
    let z := cutoff Q b s
    let rho := actualSmallRosserPlus (b * N) ⌈z⌉₊ z (Q / b)
    rho k ≠ 0 → Squarefree (b * k) ∧ (b * k).Coprime N ∧
      ((b * k : ℕ) : ℝ) < (N : ℝ) ^ (153 / 256 : ℝ) ∧ |rho k| ≤ 1 := by
  intro B p level Q b z rho hk
  have hs := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
  have hb : 0 < b := Finset.prod_pos (fun i _ => (slots_prime hs i).pos)
  have hbR : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have ha := actualSmallRosserPlus_active hk
  have hsf := actualSmallRosserSupport_squarefree _ _ _ ha.1
  have hcop := actualSmallRosserSupport_coprime_target _ _ _ ha.1
  have hcb : b.Coprime N := subproduct_coprime_target hs Finset.univ
  have hkb : k.Coprime b := hcop.of_dvd_right (dvd_mul_right _ _)
  have hkN : k.Coprime N := hcop.of_dvd_right (dvd_mul_left _ _)
  have hcap := (cell_level_bounds heta j hordinary).2
  refine ⟨(Nat.squarefree_mul hkb.symm).mpr ⟨U1011OriginalFifteenTopFourUniqueness.fullPrefix_squarefree hs, hsf⟩,
    Nat.coprime_mul_iff_left.mpr ⟨hcb, hkN⟩, ?_, actualSmallRosserPlus_abs_le_one _ _ _ _ _⟩
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  rw [Nat.cast_mul]
  exact ((mul_comm (b : ℝ) (k : ℝ)).trans_lt ((lt_div_iff₀ hbR).mp ha.2.1)).trans
    (Real.rpow_lt_rpow_of_exponent_lt hNr hcap)

private theorem gammaOneAPPart_short_bound {N X : ℕ} (hN : 1 < N)
    {E : ℕ × ℕ → Prop} (S : Finset Four) (hS : S ⊆ P5U1011JointOverlap.jointSelector N E)
    (Q s : ℝ) (hz : ∀ t ∈ S, cutoff Q (fullPrefix t) s ≤ (t.1.1 : ℝ)) :
    |gammaOneAPPart N Q (S.image fullPrefix) s (fun m => m ≤ X)| ≤
      ∑ m ∈ Finset.Icc 1 X, primeAPPrefixMaxError N m := by
  let z (t : Four) := cutoff Q (fullPrefix t) s
  let A := S.sigma (fun t => actualSmallRosserSupport (fullPrefix t * N) ⌈z t⌉₊ (z t))
  let modulus (u : Σ _ : Four, ℕ) := fullPrefix u.1 * u.2
  let F := A.filter (fun u => modulus u ≤ X)
  let weight (u : Σ _ : Four, ℕ) := actualSmallRosserPlus (fullPrefix u.1 * N)
    ⌈z u.1⌉₊ (z u.1) (Q / (fullPrefix u.1 : ℝ)) u.2
  have hinj : Set.InjOn modulus (F : Set (Σ _ : Four, ℕ)) := by
    intro u hu v hv heq
    have hu' := Finset.mem_sigma.mp (Finset.mem_filter.mp (show u ∈ F from hu)).1
    have hv' := Finset.mem_sigma.mp (Finset.mem_filter.mp (show v ∈ F from hv)).1
    have hp := U1011StaticNativeTopFourExtension.actual_native_tuple_divisor_unique
      (hS hu'.1) (hS hv'.1) (actualSmallRosserSupport_smallPrimeSupportedAt _ _ _ hu'.2)
      (actualSmallRosserSupport_smallPrimeSupportedAt _ _ _ hv'.2) (hz _ hu'.1) (hz _ hv'.1) heq
    exact Sigma.ext hp.1 (heq_of_eq hp.2)
  have hprop (u : Σ _ : Four, ℕ) (hu : u ∈ F) : 0 < modulus u ∧ modulus u ≤ X ∧ (modulus u).Coprime N := by
    obtain ⟨hu', hX⟩ := Finset.mem_filter.mp hu
    obtain ⟨ht, hk⟩ := Finset.mem_sigma.mp hu'
    have hk' := actualSmallRosserSupport_smallPrimeSupportedAt _ _ _ hk
    have hpos : 0 < fullPrefix u.1 := Finset.prod_pos (fun i _ => (slots_prime (hS ht) i).pos)
    have hcop := (actualSmallRosserSupport_coprime_target _ _ _ hk).of_dvd_right (dvd_mul_left N _)
    exact ⟨Nat.mul_pos hpos (Nat.pos_of_ne_zero hk'.1), hX,
      Nat.coprime_mul_iff_left.mpr ⟨subproduct_coprime_target (hS ht) Finset.univ, hcop⟩⟩
  have hprefix := prefix_injOn_joint.mono (show (S : Set Four) ⊆ _ from hS)
  have hsum : gammaOneAPPart N Q (S.image fullPrefix) s (fun m => m ≤ X) =
      ∑ u ∈ F, weight u * primeAPError N (modulus u) N := by
    simp only [gammaOneAPPart, Finset.sum_image hprefix, F, A, Finset.sum_filter, Finset.sum_sigma,
      weight, z, modulus]
  rw [hsum]
  calc
    _ ≤ ∑ u ∈ F, |weight u * primeAPError N (modulus u) N| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ u ∈ F, primeAPPrefixMaxError N (modulus u) := by
      apply Finset.sum_le_sum
      intro u hu
      rw [abs_mul]
      refine (mul_le_mul_of_nonneg_right (actualSmallRosserPlus_abs_le_one _ _ _ _ _) (abs_nonneg _)).trans ?_
      rw [one_mul]
      exact abs_primeAPError_le_prefix N _ (by omega) (hprop u hu).1 (hprop u hu).2.2.symm
    _ = ∑ m ∈ F.image modulus, primeAPPrefixMaxError N m := (Finset.sum_image hinj).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (by
      intro m hm
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hm
      exact Finset.mem_Icc.mpr ⟨(hprop u hu).1, (hprop u hu).2.1⟩)
      (fun m _ _ => primeAPPrefixMaxError_nonneg N m)

/-- The actual Γ1 estimate after paying the full-modulus classical short
sum. Each of the two branches is injective by the original top-four
factorization, so the ordinary BV bound pays both with weights 4 and 1. -/
theorem exists_cell_gammaOne_long {n : ℕ} (E : ℕ × ℕ → Prop)
    {eta : ℚ} (heta : 0 < eta) (j : Grid n) (hordinary : chosenTag (gridBox n j) ≠ 0)
    (epsilon reserve : ℝ) (hepsilon : 0 < epsilon) (hreserve : 0 < reserve) :
    let B := gridBox n j
    let p := boxPolicy B
    let level := (nu p B eta : ℝ) - 20 * (delta p B eta : ℝ)
    level - (∑ i : Fin 4, (B.lo i : ℝ)) ≤ (11 / 5 : ℝ) * (cutoffExponent p B eta : ℝ) →
    ∃ X : ℝ, 0 < X ∧ ∀ᶠ N : ℕ in atTop, Even N →
    let Q := (N : ℝ) ^ level
    let S := (ordinaryTuples n N E).filter (fun t => coordinates N t ∈ cell n j)
    let D := S.image fullPrefix
    gammaOne N Q D ≤
      (4 * wuUpperCoefficient (227 / 50) + wuUpperCoefficient (353 / 100) + epsilon) *
        Theta N Q D (fun _ => 1) + gammaOneLongAP N Q D X + reserve * singularNormalization N := by
  intro B p level hshort
  obtain ⟨X, hX, C, _, hBV⟩ := richert418 (3 : ℝ) (by norm_num)
  let r := reserve / 5
  have hr : 0 < r := by positivity
  have hmean := eventually_cell_gammaOne E heta j hordinary epsilon hepsilon hshort
  have hnormal := p5z_eventually_logCube_le_singularNormalization C r hr
  have ⟨hprofile, _⟩ := cell_level_bounds heta j hordinary
  refine ⟨X, hX, ?_⟩
  filter_upwards [hmean, hnormal, hBV, eventually_ge_atTop (3 : ℕ)] with N hm hn hBVN hN
  intro hEven Q S D
  have hN1 : 1 < N := by omega
  have hsupp : S ⊆ P5U1011JointOverlap.jointSelector N E :=
    fun _ ht => (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
  have hshortBound (s : ℝ) (hs : (11 / 5 : ℝ) ≤ s) :
      |gammaOneAPPart N Q D s (fun m => m ≤ panModulusCutoff N X)| ≤ r * singularNormalization N := by
    refine (gammaOneAPPart_short_bound hN1 S hsupp Q s (fun t ht => ?_)).trans ?_
    · have ⟨hRa, hZ, hcut⟩ := cell_row_bounds hN1 E heta j ht hprofile hshort
      have hsR := (Real.one_lt_rpow (by exact_mod_cast hN1)
        (by norm_num : (0 : ℝ) < 417 / 5000)).trans_le hRa
      have hz : cutoff Q (fullPrefix t) s ≤ cutoff Q (fullPrefix t) (11 / 5) :=
        Real.rpow_le_rpow_of_exponent_le hsR.le (one_div_le_one_div_of_le (by norm_num) hs)
      exact hz.trans (hcut.trans hZ)
    · exact (show _ ≤ C * (N : ℝ) / Real.log (N : ℝ) ^ 3 from by
        simpa only [Real.rpow_ofNat] using hBVN (by omega)).trans hn
  have hsplit (s : ℝ) :
      (∑ b ∈ D, nativeUpperRemainder N b ⌈cutoff Q b s⌉₊ (cutoff Q b s) (Q / b)) =
        gammaOneAPPart N Q D s (fun m => m ≤ panModulusCutoff N X) +
        gammaOneAPPart N Q D s (fun m => panModulusCutoff N X < m) := by
    simp only [gammaOneAPPart, nativeUpperRemainder, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro k _
    by_cases h : b * k ≤ panModulusCutoff N X
    · simp [h, not_lt_of_ge h]
    · simp [h, lt_of_not_ge h]
  have hA : gammaOneAP N Q D ≤ gammaOneLongAP N Q D X + reserve * singularNormalization N := by
    simp only [gammaOneAP, gammaOneLongAP, Finset.sum_add_distrib, ← Finset.mul_sum, hsplit]
    have h1 := (le_abs_self _).trans (hshortBound (227 / 50) (by norm_num))
    have h2 := (le_abs_self _).trans (hshortBound (353 / 100) (by norm_num))
    dsimp only [r] at h1 h2
    linarith only [h1, h2]
  have hm' := hm hEven
  exact hm'.trans ((add_le_add_right hA _).trans_eq (by ring))

/-- The original upper endpoints of the Γ2, Γ3 and Γ4 windows, in order. -/
def singletonArgs : Fin 3 → ℝ := ![11 / 5, 29 / 10, 61 / 25]

/-- The three original negative singleton counts in the 21-term sum. -/
def gammaTwoFour (N : ℕ) (Q : ℝ) (D : Finset ℕ) : ℝ :=
  ∑ b ∈ D, ∑ i : Fin 3,
    fourthRowMotherSingle N b (b * N) (cutoff Q b (227 / 50)) (cutoff Q b (singletonArgs i))

private def gammaTwoFourAPPart (N : ℕ) (Q : ℝ) (D : Finset ℕ) (beta : ℝ)
    (keep : ℕ → Prop) [DecidablePred keep] : ℝ :=
  ∑ b ∈ D, ∑ i : Fin 3,
    ∑ p ∈ primeWindow (b * N) (cutoff Q b (227 / 50)) (cutoff Q b (singletonArgs i)),
      let z := cutoff Q b (227 / 50)
      let R := Q / ((b * p : ℕ) : ℝ)
      let w := (N : ℝ) ^ (beta ^ 2)
      ∑ e ∈ actualLowerSmallRoughModuli (singletonRetainEven R) ((b * p) * N) N w z,
        if keep ((b * p) * e) then
          actualLowerSmallRoughRho (singletonRetainEven R) ((b * p) * N) N w z ((N : ℝ) ^ beta) e *
            primeAPError N ((b * p) * e) N else 0

/-- Signed lower-sieve remainder on the complete long physical moduli of
the three singleton windows. -/
def gammaTwoFourLongAP (N : ℕ) (Q : ℝ) (D : Finset ℕ) (beta X : ℝ) : ℝ :=
  gammaTwoFourAPPart N Q D beta (fun m => panModulusCutoff N X < m)

/-- The child modulus of each actual negative singleton stays under the
original cap after its common-beta attachment. -/
theorem cell_gammaTwoFour_native_scope {n N : ℕ} (hN : 1 < N) {E : ℕ × ℕ → Prop}
    {eta : ℚ} (heta : 0 < eta) (j : Grid n) (hordinary : chosenTag (gridBox n j) ≠ 0)
    {t : Four} (ht : t ∈ (ordinaryTuples n N E).filter (fun u => coordinates N u ∈ cell n j))
    (beta : ℝ) (i : Fin 3) {q k : ℕ} :
    let B := gridBox n j
    let p := boxPolicy B
    let level := (nu p B eta : ℝ) - 20 * (delta p B eta : ℝ)
    let Q := (N : ℝ) ^ level
    let b := fullPrefix t
    let z := cutoff Q b (227 / 50)
    let R := Q / ((b * q : ℕ) : ℝ)
    let w := (N : ℝ) ^ (beta ^ 2)
    let rho := actualLowerSmallRoughRho (singletonRetainEven R) ((b * q) * N) N w z ((N : ℝ) ^ beta)
    level - (∑ i : Fin 4, (B.lo i : ℝ)) ≤ (11 / 5 : ℝ) * (cutoffExponent p B eta : ℝ) →
    level + beta < 153 / 256 →
    q ∈ primeWindow (b * N) z (cutoff Q b (singletonArgs i)) →
    k ∈ actualLowerSmallRoughModuli (singletonRetainEven R) ((b * q) * N) N w z → rho k ≠ 0 →
    Squarefree (b * q * k) ∧ (b * q * k).Coprime N ∧
      ((b * q * k : ℕ) : ℝ) < (N : ℝ) ^ (153 / 256 : ℝ) ∧ |rho k| ≤ 1 := by
  intro B p level Q b z R w rho hshort hbeta hq hk hnonzero
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  have hNp := zero_lt_one.trans hNr
  have hs := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
  have hprofile := (cell_level_bounds heta j hordinary).1
  have hRa := (cell_row_bounds hN E heta j ht hprofile hshort).1
  let L := Q / (b : ℝ)
  have hL : 1 < L := (Real.one_lt_rpow hNr (by norm_num : (0 : ℝ) < 417 / 5000)).trans_le hRa
  have hLp := zero_lt_one.trans hL
  obtain ⟨hqP, hqcop, _, hqhi⟩ := mem_primeWindow.mp hq
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr hqP.pos
  have hR : R = L / (q : ℝ) := by
    simp only [R, L, Nat.cast_mul, div_eq_mul_inv, mul_inv_rev]
    ring
  have hsz : (1 / (227 / 50) : ℝ) + 1 / singletonArgs i ≤ 1 := by
    fin_cases i <;> norm_num [singletonArgs]
  have hz1 : 1 < z := Real.one_lt_rpow hL (by norm_num)
  have hzR : z ≤ R := by
    rw [hR, le_div_iff₀ hq0]
    calc
      _ ≤ z * cutoff Q b (singletonArgs i) := mul_le_mul_of_nonneg_left hqhi.le (zero_le_one.trans hz1.le)
      _ = L ^ (1 / (227 / 50) + 1 / singletonArgs i : ℝ) := (Real.rpow_add hLp _ _).symm
      _ ≤ _ := (Real.rpow_le_rpow_of_exponent_le hL.le hsz).trans_eq (Real.rpow_one _)
  have hmod := singleton_common_beta_modulus_lt (hz1.trans_le hzR) hzR hnonzero
  have hb : 0 < b := Finset.prod_pos (fun i _ => (slots_prime hs i).pos)
  have hparent : (0 : ℝ) < (b * q : ℕ) := Nat.cast_pos.mpr (Nat.mul_pos hb hqP.pos)
  have hsf := actualLowerSmallRoughModuli_squarefree _ _ _ _ _ hk
  have hkcop := actualLowerSmallRoughModuli_coprime_target _ _ _ _ _ hk
  have hqcb := hqcop.of_dvd_right (dvd_mul_right b N)
  have hqcN := hqcop.of_dvd_right (dvd_mul_left N b)
  have hkb := hkcop.of_dvd_right (dvd_mul_right (b * q) N)
  have hkN := hkcop.of_dvd_right (dvd_mul_left N (b * q))
  have hbN := subproduct_coprime_target hs Finset.univ
  refine ⟨(Nat.squarefree_mul hkb.symm).mpr ⟨(Nat.squarefree_mul hqcb.symm).mpr
      ⟨U1011OriginalFifteenTopFourUniqueness.fullPrefix_squarefree hs, hqP.squarefree⟩, hsf⟩,
    Nat.coprime_mul_iff_left.mpr ⟨Nat.coprime_mul_iff_left.mpr ⟨hbN, hqcN⟩, hkN⟩,
    ?_, actualLowerSmallRoughRho_abs_le_one _ _ _ _ _ _ _⟩
  rw [Nat.cast_mul]
  calc
    _ < ((b * q : ℕ) : ℝ) * (R * (N : ℝ) ^ beta) := mul_lt_mul_of_pos_left hmod hparent
    _ = (N : ℝ) ^ (level + beta) := by
      rw [Real.rpow_add hNp]
      change _ = Q * (N : ℝ) ^ beta
      change _ * ((Q / ↑(b * q)) * (N : ℝ) ^ beta) = _
      field_simp [hparent.ne']
    _ < _ := Real.rpow_lt_rpow_of_exponent_lt hNr hbeta

/-- The ordinary lower bounds for Γ2–Γ4 on the same four-prime cell.
One beta is used on all three windows, with room below the original
full-modulus cap. The classical short sum is paid before the long signed
sum is consumed in the negative direction. -/
theorem exists_cell_gammaTwoFour_long {n : ℕ} (E : ℕ × ℕ → Prop)
    {eta : ℚ} (heta : 0 < eta) (j : Grid n) (hordinary : chosenTag (gridBox n j) ≠ 0)
    (epsilon reserve : ℝ) (hepsilon : 0 < epsilon) (hreserve : 0 < reserve) :
    let B := gridBox n j
    let p := boxPolicy B
    let level := (nu p B eta : ℝ) - 20 * (delta p B eta : ℝ)
    level - (∑ i : Fin 4, (B.lo i : ℝ)) ≤ (11 / 5 : ℝ) * (cutoffExponent p B eta : ℝ) →
    ∃ beta : ℝ, 0 < beta ∧ beta < 1 / 8 ∧ level + beta < 153 / 256 ∧
      beta ^ 2 ≤ (417 / 5000 : ℝ) / (227 / 50) ∧
      ∃ X : ℝ, 0 < X ∧ ∀ᶠ N : ℕ in atTop, Even N →
        let Q := (N : ℝ) ^ level
        let S := (ordinaryTuples n N E).filter (fun t => coordinates N t ∈ cell n j)
        let D := S.image fullPrefix
        ((∑ i : Fin 3, singletonBase (227 / 50) (singletonArgs i)) - epsilon) *
          Theta N Q D (fun _ => 1) + gammaTwoFourLongAP N Q D beta X -
          reserve * singularNormalization N ≤ gammaTwoFour N Q D := by
  intro B p level hshort
  let a : ℝ := 417 / 5000
  let e := a / (227 / 50)
  have ha : 0 < a := by norm_num [a]
  have he : 0 < e := by dsimp only [e]; positivity
  have ⟨hprofile, hlevel⟩ := cell_level_bounds heta j hordinary
  let δ := min 1 (epsilon / 18)
  have hδ : 0 < δ := lt_min zero_lt_one (by linarith only [hepsilon])
  have hbetaMax : 0 < (153 / 256 : ℝ) - level := sub_pos.mpr hlevel
  obtain ⟨beta, hβ, hβeight, hβcap, hβe, Tchild, _, hchild⟩ :=
    exists_singleton_common_beta_log_child_lower he hδ hbetaMax
  let childError (N d cap : ℕ) (z R : ℝ) :=
    singletonCommonBetaRemainder N d cap ((N : ℝ) ^ (beta ^ 2)) z R ((N : ℝ) ^ beta)
  have hδeps : δ ≤ (epsilon / 3) / 6 := by
    exact (min_le_right _ _).trans_eq (by ring)
  obtain ⟨T, hT, hwindow⟩ := negative_singleton_native_window_lower he (show 0 < epsilon / 3 by positivity)
    hδ (min_le_left _ _) hδeps Tchild childError hchild
  obtain ⟨X, hX, C, _, hshortAP⟩ := common_beta_short_marked_singleton_log_saving_on_windows
    (ι := Four) (rank := 4) (beta := beta) (U := 3) he (W := 1) zero_le_one (by norm_num)
  have hpay := p5z_eventually_logCube_le_singularNormalization C reserve hreserve
  refine ⟨beta, hβ, hβeight, by linarith only [hβcap], hβe, X, hX, ?_⟩
  filter_upwards [eventually_ge_atTop T, hshortAP, hpay] with N hNT hshortN hpayN
  intro hEven Q S D
  have hN : 1 < N := by have := hT.trans hNT; omega
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  have hQN : Q ≤ (N : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hNr.le (hlevel.le.trans (by norm_num))).trans_eq (Real.rpow_one _)
  have hS : S ⊆ P5U1011JointOverlap.jointSelector N E :=
    fun _ ht => (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
  have hprefix := prefix_injOn_joint.mono (show (S : Set Four) ⊆ _ from hS)
  have hdata (t : Four) (ht : t ∈ S) :
      0 < fullPrefix t ∧ 1 < Q / (fullPrefix t : ℝ) ∧
      (N : ℝ) ^ e ≤ cutoff Q (fullPrefix t) (227 / 50) ∧ cutoff Q (fullPrefix t) (227 / 50) ≤ N := by
    have ⟨hRa, hz, hcut⟩ := cell_row_bounds hN E heta j ht hprofile hshort
    have hR := (Real.one_lt_rpow hNr ha).trans_le hRa
    refine ⟨Finset.prod_pos (fun i _ => (slots_prime (hS ht) i).pos), hR, ?_, ?_⟩
    · calc
        _ = ((N : ℝ) ^ a) ^ (1 / (227 / 50) : ℝ) := by
          dsimp only [e]
          rw [← Real.rpow_mul (Nat.cast_nonneg _), div_eq_mul_inv, one_div]
        _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) a) hRa (by norm_num)
    · have hcut' : cutoff Q (fullPrefix t) (227 / 50) ≤ cutoff Q (fullPrefix t) (11 / 5) :=
        Real.rpow_le_rpow_of_exponent_le hR.le (by norm_num)
      have h1 := (mem_chenAdditivePrimeCarrier.mp (joint_carrier_order (hS ht)).1).1
      exact hcut'.trans (hcut.trans (hz.trans (by exact_mod_cast h1.le)))
  have hargs (i : Fin 3) : 2 ≤ singletonArgs i ∧ singletonArgs i ≤ 227 / 50 ∧
      2 ≤ (227 / 50 : ℝ) * (1 - 1 / singletonArgs i) := by
    fin_cases i <;> norm_num [singletonArgs]
  let K := (∑ i : Fin 3, singletonBase (227 / 50) (singletonArgs i)) - epsilon
  let z (b : ℕ) := cutoff Q b (227 / 50)
  let R (b : ℕ) (q : ℕ) := Q / ((b * q : ℕ) : ℝ)
  let P (b : ℕ) (i : Fin 3) := primeWindow (b * N) (z b) (cutoff Q b (singletonArgs i))
  have hrow (b : ℕ) (hb : b ∈ D) : K * atomTheta N b (Q / b) +
      (∑ i : Fin 3, ∑ q ∈ P b i, childError N (b * q) N (z b) (R b q)) ≤
      ∑ i : Fin 3, fourthRowMotherSingle N b (b * N) (z b) (cutoff Q b (singletonArgs i)) := by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨hd, hR, hlow, hcap⟩ := hdata t ht
    have hh := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 3))) (fun i _ =>
      hwindow N (fullPrefix t) N hNT hEven hd Q (227 / 50) (singletonArgs i) hQN hR
        (hargs i).1 (hargs i).2.1 (by norm_num) (hargs i).2.2 hlow hcap)
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib] at hh
    have hε : (∑ _i : Fin 3, epsilon / 3) = epsilon := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      ring
    rw [hε] at hh
    exact hh
  have hΘ : (∑ b ∈ D, atomTheta N b (Q / b)) = Theta N Q D (fun _ => 1) := by
    unfold Theta
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun b _ => by simp only [one_mul, atomTheta]; ring)
  have hsplit (b q : ℕ) :
      childError N (b * q) N (z b) (R b q) =
      ∑ e' ∈ actualLowerSmallRoughModuli (singletonRetainEven (R b q)) ((b * q) * N) N
        ((N : ℝ) ^ (beta ^ 2)) (z b),
        ((if (b * q) * e' ≤ panModulusCutoff N X then
            actualLowerSmallRoughRho (singletonRetainEven (R b q)) ((b * q) * N) N
              ((N : ℝ) ^ (beta ^ 2)) (z b) ((N : ℝ) ^ beta) e' * primeAPError N ((b * q) * e') N else 0) +
          (if panModulusCutoff N X < (b * q) * e' then
            actualLowerSmallRoughRho (singletonRetainEven (R b q)) ((b * q) * N) N
              ((N : ℝ) ^ (beta ^ 2)) (z b) ((N : ℝ) ^ beta) e' * primeAPError N ((b * q) * e') N else 0)) := by
    unfold childError singletonCommonBetaRemainder
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : (b * q) * k ≤ panModulusCutoff N X
    · simp only [if_pos hk, if_neg (not_lt_of_ge hk), add_zero]
    · simp only [if_neg hk, if_pos (lt_of_not_ge hk), zero_add]
  have herror : (∑ b ∈ D, ∑ i : Fin 3, ∑ q ∈ P b i, childError N (b * q) N (z b) (R b q)) =
      gammaTwoFourAPPart N Q D beta (fun m => m ≤ panModulusCutoff N X) + gammaTwoFourLongAP N Q D beta X := by
    simp only [gammaTwoFourLongAP, gammaTwoFourAPPart, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl
      (fun i _ => Finset.sum_congr rfl (fun q _ => hsplit b q)))
  have hsum := Finset.sum_le_sum (s := D) hrow
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hΘ, herror] at hsum
  have hf (t : Four) (ht : t ∈ S) (i : Fin 4) : (N : ℝ) ^ e ≤ (slots t i : ℝ) := by
    exact (Real.rpow_le_rpow_of_exponent_le hNr.le
      (div_le_self ha.le (by norm_num : (1 : ℝ) ≤ 227 / 50))).trans (joint_slot_floor hN (hS ht) i)
  have hshortBound : |gammaTwoFourAPPart N Q D beta (fun m => m ≤ panModulusCutoff N X)| ≤
      reserve * singularNormalization N := by
    have hh := hshortN N (fun _ => Q) (fun t i => P (fullPrefix t) i) (fun t _ _ => z (fullPrefix t))
      S fullPrefix (fun _ => 1) slots U1011OriginalSixteenNativeHarmonic.slots_injective.injOn
      (fun _ _ => rfl) (fun t ht => slots_prime (hS ht))
      (fun t ht => subproduct_coprime_target (hS ht) Finset.univ) hf
      (fun t ht i q hq => by
        obtain ⟨hprime, hcop, hlo, _⟩ := mem_primeWindow.mp hq
        exact ⟨hprime, hcop, (hdata t ht).2.2.1.trans hlo⟩)
      (fun _ _ => by norm_num)
    apply le_trans _ hpayN
    simpa only [gammaTwoFourAPPart, D, Finset.sum_image hprefix, one_mul, P, z, Real.rpow_ofNat] using hh
  change K * Theta N Q D (fun _ => 1) + gammaTwoFourLongAP N Q D beta X -
    reserve * singularNormalization N ≤ gammaTwoFour N Q D
  change _ ≤ gammaTwoFour N Q D at hsum
  linarith only [hsum, (abs_le.mp hshortBound).1]

/-- The two ordinary pair counts and the remaining switched occurrences
of the quotient comparison, with their original window endpoints. -/
def gammaFiveTwentyOne (N : ℕ) (Q : ℝ) (D : Finset ℕ) : ℝ :=
  ∑ b ∈ D,
    let a := cutoff Q b (227 / 50)
    let u := cutoff Q b (353 / 100)
    let v := cutoff Q b (29 / 10)
    let w := cutoff Q b (61 / 25)
    let f := cutoff Q b (11 / 5)
    fourthRowMotherPair N b N a v a v + fourthRowMotherPair N b N a u v w +
      P2EnhancedTwentyOneQuotientFinite.quotientSwitched N b N a u v w f

/-- The actual short-seed comparison after the first four ordinary
occurrences. Each long remainder retains the sign of its own occurrence. -/
theorem exists_cell_short_seed_with_first_four {n : ℕ} (E : ℕ × ℕ → Prop)
    {eta : ℚ} (heta : 0 < eta) (j : Grid n) (hordinary : chosenTag (gridBox n j) ≠ 0)
    (epsilon reserve : ℝ) (hepsilon : 0 < epsilon) (hreserve : 0 < reserve) :
    let B := gridBox n j
    let p := boxPolicy B
    let level := (nu p B eta : ℝ) - 20 * (delta p B eta : ℝ)
    level - (∑ i : Fin 4, (B.lo i : ℝ)) ≤ (11 / 5 : ℝ) * (cutoffExponent p B eta : ℝ) →
    ∃ beta : ℝ, 0 < beta ∧ beta < 1 / 8 ∧ level + beta < 153 / 256 ∧
      beta ^ 2 ≤ (417 / 5000 : ℝ) / (227 / 50) ∧
      ∃ X₁ X₂ : ℝ, 0 < X₁ ∧ 0 < X₂ ∧ ∀ᶠ N : ℕ in atTop, Even N →
        let Q := (N : ℝ) ^ level
        let S := (ordinaryTuples n N E).filter (fun t => coordinates N t ∈ cell n j)
        let D := S.image fullPrefix
        5 * (∑ t ∈ S, U11Adaptive.weight N t) ≤
          (4 * wuUpperCoefficient (227 / 50) + wuUpperCoefficient (353 / 100) -
            (∑ i : Fin 3, singletonBase (227 / 50) (singletonArgs i)) + epsilon) *
              Theta N Q D (fun _ => 1) + gammaFiveTwentyOne N Q D +
            gammaOneLongAP N Q D X₁ - gammaTwoFourLongAP N Q D beta X₂ + reserve * singularNormalization N := by
  intro B p level hshort
  let e := epsilon / 3
  let r := reserve / 2
  have he : 0 < e := by dsimp only [e]; positivity
  have hr : 0 < r := by dsimp only [r]; positivity
  obtain ⟨X₁, hX₁, hbase⟩ := exists_cell_gammaOne_long E heta j hordinary e r he hr hshort
  obtain ⟨beta, hβ, hβ8, hβlevel, hβfloor, X₂, hX₂, hnegative⟩ :=
    exists_cell_gammaTwoFour_long E heta j hordinary e r he hr hshort
  refine ⟨beta, hβ, hβ8, hβlevel, hβfloor, X₁, X₂, hX₁, hX₂, ?_⟩
  have hcomparison := eventually_cell_short_seed E heta j hordinary e he hshort
  filter_upwards [hcomparison, hbase, hnegative] with N hcount hbox hneg
  intro hEven Q S D
  have hsplit : weightedQuotient N Q D (fun _ => 1) ≤
      gammaOne N Q D - gammaTwoFour N Q D + gammaFiveTwentyOne N Q D := by
    unfold weightedQuotient gammaOne gammaTwoFour gammaFiveTwentyOne
    simp only [one_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro b _
    simp only [P2EnhancedTwentyOneSameQWeighted.localQuotient,
      P2EnhancedTwentyOneQuotientFinite.quotientLocal, Fin.sum_univ_succ, Fin.sum_univ_zero,
      singletonArgs, Matrix.cons_val_zero, Matrix.cons_val_succ, add_zero]
    have hmono (u : ℝ) : fourthRowMotherSingle N b (b * N) (cutoff Q b (227 / 50)) u ≤
        fourthRowMotherSingle N b N (cutoff Q b (227 / 50)) u := by
      unfold fourthRowMotherSingle
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro q hq
        obtain ⟨hp, hcop, hlo, hhi⟩ := mem_primeWindow.mp hq
        exact mem_primeWindow.mpr ⟨hp, hcop.of_dvd_right (dvd_mul_left N b), hlo, hhi⟩
      · intro q _ _
        unfold sourceSieveCount
        positivity
    linarith only [hmono (cutoff Q b (11 / 5)), hmono (cutoff Q b (29 / 10)), hmono (cutoff Q b (61 / 25))]
  have h := hcount hEven
  change _ ≤ weightedQuotient N Q D (fun _ => 1) + e * Theta N Q D (fun _ => 1) at h
  have h' := h.trans (add_le_add_left hsplit _)
  have hx := hbox hEven
  have hy := hneg hEven
  dsimp only [e, r] at h' hx hy
  linarith only [h', hx, hy]

end

end ImbalancedChen.P5Z.U1011OriginalSameQSeed
