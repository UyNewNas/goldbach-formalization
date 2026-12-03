import ImbalancedChen.P5ZU1011OriginalSixteenJointNearCapCompiler
import ImbalancedChen.P5ZU1011StaticNativeTopFourExtension
import ImbalancedChen.P2EnhancedTwentyOneSourceComparison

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
  have hc := (boxPolicy_certificate B hordinary).2
  have hBvalid : B.Valid := gridBox_valid n j
  have hpar := rational_parameters p B eta hBvalid (gridBox_lower_positive n j 3) hc heta
  have hδ : 0 < (delta p B eta : ℝ) := Rat.cast_pos.mpr hpar.2.2.1
  have ha0 : 0 ≤ a := by norm_num [a]
  have hfloor (i : Fin 4) : a ≤ (B.lo i : ℝ) := by
    change a ≤ ((gridBox n j).lo i : ℝ)
    rw [cast_grid_lo]
    unfold logPrimeMeshLo logPrimeMeshPoint logPrimeMeshStep
    have ha : (lower : ℝ) = a := by norm_num [lower, a, Rat.cast_div]
    rw [← ha]
    have hw : 0 ≤ (upper : ℝ) - (lower : ℝ) := by norm_num [upper, lower]
    have hi : 0 ≤ (j i : ℕ) := Nat.zero_le _
    exact le_add_of_nonneg_right (mul_nonneg (by exact_mod_cast hi) (div_nonneg hw (by positivity)))
  have hR : a ≤ (physicalResidual p B eta : ℝ) := by
    have hg := fullUpper_le_G p B 3
    rw [lastUpper_eq_Tplus] at hg
    have hh : Tplus B + B.lo 3 ≤ G p B :=
      (add_le_add_right (hBvalid 3) (Tplus B)).trans hg
    have hb := NearCapRationalParameters.residual_lower (G p B) (capLower p B) eta (Tplus B) (B.lo 3) hh
    change B.lo 3 + 44 * delta p B eta ≤ physicalResidual p B eta at hb
    have hbR : (B.lo 3 : ℝ) + 44 * (delta p B eta : ℝ) ≤ (physicalResidual p B eta : ℝ) := by
      exact_mod_cast hb
    linarith only [hbR, hfloor 3, hδ]
  have hlevel : level ≤ 1 := by
    have hpc : (nu p B eta : ℝ) < (capLower p B : ℝ) := Rat.cast_lt.mpr hpar.2.1
    have hco := (cap_bounds p B (corner_mem_region B hBvalid)).1
    have hcorner (i : Fin 4) : 0 ≤ corner B i := ha0.trans (hfloor i)
    have hcap : cap p (corner B) ≤ 1 := by
      unfold cap
      split_ifs with hp
      · apply (min_le_right _ _).trans
        have hmass : 0 ≤ selectedMass p (corner B) := by
          unfold selectedMass
          exact Finset.sum_nonneg (fun i _ => ite_nonneg (hcorner i) le_rfl)
        linarith only [hmass]
      · linarith only [hcorner 2]
    change (nu p B eta : ℝ) - 20 * (delta p B eta : ℝ) ≤ 1
    linarith only [hpc, hco, hcap, hδ]
  filter_upwards [eventually_ge_atTop N₀] with N hNT
  intro hEven Q S D
  have hN : 1 < N := by omega
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN
  have hNp := zero_lt_one.trans hN1
  have hcell (t : Four) (ht : t ∈ S) :
      1 < Q / (fullPrefix t : ℝ) ∧ cutoff Q (fullPrefix t) (11 / 5) ≤ (t.1.2 : ℝ) ∧
        (N : ℝ) ^ (a / (227 / 50)) ≤ cutoff Q (fullPrefix t) (227 / 50) := by
    obtain ⟨htord, hj⟩ := Finset.mem_filter.mp ht
    have hs := (Finset.mem_filter.mp htord).1
    have ho : ownerBox n N t = B := by unfold ownerBox; rw [owner_eq_of_mem n hj]
    have hp : selectedPolicy n N t = p := congrArg boxPolicy ho
    have hB := cell_subset_closed_box n j hj
    have hL := (compiled_legality hN heta htord).2.1
    have hZ := (compiled_legality hN heta htord).2.2.1
    change 1 < rowD (selectedPolicy n N t) (ownerBox n N t) eta N at hL
    change rowZ (selectedPolicy n N t) (ownerBox n N t) eta N ≤ (t.1.1 : ℝ) at hZ
    rw [ho, hp] at hL hZ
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
    have hL' : rowD p B eta N ≤ Q / (fullPrefix t : ℝ) := by
      rw [hres, rowD]
      apply Real.rpow_le_rpow_of_exponent_le hN1.le
      simp only [physicalResidual, Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat]
      linarith only [hupper, show level = (nu p B eta : ℝ) - 20 * (delta p B eta : ℝ) from rfl]
    have hZ' : cutoff Q (fullPrefix t) (11 / 5) ≤ rowZ p B eta N := by
      unfold cutoff rowZ
      rw [hres, ← Real.rpow_mul hNp.le]
      apply Real.rpow_le_rpow_of_exponent_le hN1.le
      linarith only [hlower, hshort]
    refine ⟨hL.trans_le hL', ?_, ?_⟩
    · exact hZ'.trans (hZ.trans (by exact_mod_cast (joint_carrier_order hs).2.2.2.2.1.le))
    · unfold cutoff
      rw [hres, ← Real.rpow_mul hNp.le]
      apply Real.rpow_le_rpow_of_exponent_le hN1.le
      simp only [physicalResidual, Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat] at hR
      have hLT : a ≤ level - T := by
        linarith only [hR, hupper, show level = (nu p B eta : ℝ) - 20 * (delta p B eta : ℝ) from rfl]
      rw [div_eq_mul_inv, one_div]
      exact mul_le_mul_of_nonneg_right hLT (by positivity)
  have hpoint (t : Four) (ht : t ∈ S) : U11Adaptive.weight N t ≤
      (sourceSieveCount N (fullPrefix t) (fullPrefix t * N) (cutoff Q (fullPrefix t) (11 / 5)) : ℝ) := by
    change ((chenSiftedQuotientPrimeSource N (P5U10OriginalMean.multiplier t) (t.1.2 : ℝ)).card : ℝ) ≤ _
    rw [← fullPrefix_eq_multiplier]
    refine le_trans ?_ (quotient_le_sourceCount N (fullPrefix t) _)
    exact Nat.cast_le.mpr (Finset.card_le_card
      (U11LoweredRosser.siftedSource_subset_lowered N (fullPrefix t) _ _ (hcell t ht).2.1))
  have huniq : Set.InjOn fullPrefix (S : Set Four) := by
    intro t ht u hu h
    have ht' := (Finset.mem_filter.mp (Finset.mem_filter.mp (show t ∈ S from ht)).1).1
    have hu' := (Finset.mem_filter.mp (Finset.mem_filter.mp (show u ∈ S from hu)).1).1
    have h1 : SmallPrimeSupportedAt (1 : ℝ) 1 := by simp [SmallPrimeSupportedAt]
    have htpos := (slots_prime ht' 3).one_lt
    have hupos := (slots_prime hu' 3).one_lt
    have htZ : (1 : ℝ) ≤ (t.1.1 : ℝ) := by exact_mod_cast htpos.le
    have huZ : (1 : ℝ) ≤ (u.1.1 : ℝ) := by exact_mod_cast hupos.le
    exact (U1011StaticNativeTopFourExtension.actual_native_tuple_divisor_unique ht' hu' h1 h1 htZ huZ
      (by simpa only [mul_one] using h)).1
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
  · exact (Real.rpow_le_rpow_of_exponent_le hN1.le hlevel).trans_eq (Real.rpow_one _)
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
    rw [heq, ← slot_rpow hN hs i]
    have hi := (mem_logPrimeBox.mp (joint_coordinates_cube hN hs)) i
    apply Real.rpow_le_rpow_of_exponent_le hN1.le
    have hia : a ≤ coordinates N t i := by simpa [lower, a, Rat.cast_div] using hi.1
    exact (div_le_self ha0 (by norm_num : (1 : ℝ) ≤ 227 / 50)).trans hia
  · intro b hb
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hb
    exact (hcell t ht).2.2

end

end ImbalancedChen.P5Z.U1011OriginalSameQSeed
