import ImbalancedChen.P5ZU1011OriginalSameQSeedFeedbackCounts
import ImbalancedChen.P5OriginalOrdinaryPresievedDensityComparison
import Batteries.Tactic.OpenPrivate

/-! The retained Gamma7/Gamma8 count, with the literal feedback complement
and its own moving cutoff, on one common attached beta coefficient.
No comparison between raw native and attached signed AP sums is assumed. -/
namespace ImbalancedChen.P5Z.U1011OriginalSameQSeed
noncomputable section
open Classical Finset Filter U11Integral Wu2008DoubleSieve
open scoped BigOperators Topology
open U1011OriginalFifteenNativeGridCells U1011OriginalSixteenArithmeticProducts
open U1011OriginalSixteenPolicyBank U1011OriginalSixteenPolicyBank.BoxCertificates
open U1011OriginalSixteenStaticCellWinner (chosenTag)
open U1011OriginalSixteenStaticNativeCompiler (boxPolicy)
open U1011OriginalSixteenNearCapBoxProfiles
open U1011OriginalSixteenJointNearCapCompiler (ordinaryTuples rowZ)
open P2EnhancedTwentyOneSameQWeighted (cutoff Theta)
open P2EnhancedTwentyOneTrimError (cleanCount cleanCount_le_literalCount)
open P2EnhancedLiteralSieveError (literalCarrier literalCount)
open P5U6CausalLevelGeometry (a nativeUpperDensity_bound manuscriptWSeedMovingPairIntegral)
open P2EnhancedSingletonNativeLower (physicalPrimeSum_eq_density_add_remainder
  sieveCount_eq_prime_indicator_sum coprime_native_iff)
open P5U1011JointOverlap (joint_carrier_order)
open OriginalOrdinaryCommonBetaModel OriginalOrdinaryBetaRegroup
open OriginalOrdinaryPresievedDensityComparison
open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne (jr1965F_eq_of_le_three)
open MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
open private movingChildCutoff movingPair_child_geometry from ImbalancedChen.P5ZU1011OriginalSameQSeedMovingPairs
open private retainedPairFamily retainedPairActualCut retainedPairNativeCut
  literalRetainedPairComplement retainedPair_mask_iff retainedPairTheta_split
  retainedPair_centre_le movingRemainder moving_remainder_le_retained
  from ImbalancedChen.P5ZU1011OriginalSameQSeedFeedbackCounts

/-- The signed AP term for the retained, not full, moving pair family.
The complete modulus is m*d, and the common beta is fixed before N. -/
def seedRetainedMovingPresievedAP (N : ℕ) (Q : ℝ) (D : Finset ℕ) (beta : ℝ) : ℝ :=
  ∑ b ∈ D, ∑ i : Fin 2, ∑ p ∈ seedRetainedPairComplement true N Q b i,
    let m := b * p.1 * p.2
    let z := movingChildCutoff Q b p
    let L := Q / (m : ℝ)
    let w := (N : ℝ) ^ (beta ^ 2)
    let B := (N : ℝ) ^ beta
    ∑ d ∈ actualSmallRoughModuli (ordinaryRetainOdd L) N N w z,
      actualSmallRoughRho (ordinaryRetainOdd L) N N w z B d * primeAPError N (m*d) N

set_option maxHeartbeats 2000000 in
/-- The actual moving residual count consumed by F086, after removing
the extracted feedback mass. The original native density controls the
main term; all AP terms use the same attached coefficient. The remaining
analytic obligation is exactly the displayed signed AP sum. -/
theorem exists_cell_moving_retained_presieved_upper {n : ℕ} (E : ℕ × ℕ → Prop)
    {eta : ℚ} (heta : 0 < eta) (j : Grid n) (hordinary : chosenTag (gridBox n j) ≠ 0)
    (epsilon integralError reserve betaMax : ℝ)
    (hepsilon : 0 < epsilon) (hi : 0 < integralError) (hreserve : 0 < reserve) (hbetaMax : 0 < betaMax) :
    let B := gridBox n j
    let p := boxPolicy B
    let level := (nu p B eta : ℝ) - 20 * (delta p B eta : ℝ)
    level - (∑ i : Fin 4, (B.lo i : ℝ)) ≤ (11 / 5 : ℝ) * (cutoffExponent p B eta : ℝ) →
    ∃ beta : ℝ, 0 < beta ∧ beta < betaMax ∧ beta < 1/8 ∧ beta^2 ≤ a/20 ∧
      level + beta < 153/256 ∧ ∀ᶠ N : ℕ in atTop, Even N →
      let Q := (N : ℝ) ^ level
      let S := (ordinaryTuples n N E).filter (fun t => coordinates N t ∈ cell n j)
      let D := S.image fullPrefix
      (∑ t ∈ S, ∑ i : Fin 2, movingRemainder N Q (fullPrefix t) i) ≤
      (1 + epsilon) * (((∑ i : Fin 2, manuscriptWSeedMovingPairIntegral i)
        + integralError) * Theta N Q D (fun _ => 1) - seedExtractedPairMass true N Q D) +
        seedRetainedMovingPresievedAP N Q D beta + reserve * singularNormalization N := by
  intro B p level hshort
  have ⟨hprofile,hlevel⟩ := cell_level_bounds heta j hordinary
  let bMax := min betaMax (min (a/40) ((153/256:ℝ)-level))
  have hbMax : 0 < bMax := lt_min hbetaMax (lt_min (by norm_num [a]) (sub_pos.mpr hlevel))
  obtain ⟨beta,hβ,hβ8,hβmax,_,N₀,hN₀,hden⟩ :=
    exists_common_beta_ordinary_density_comparison 1 1 (epsilon/2) bMax
      zero_lt_one zero_lt_one (half_pos hepsilon) hbMax
  have hbM : beta < betaMax := hβmax.trans_le (min_le_left _ _)
  have hbSmall : beta < a/40 := hβmax.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hbLevel : level+beta < (153/256:ℝ) := by
    have hh := hβmax.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    linarith
  have hb2 : beta^2 ≤ a/20 := by
    have hh : beta^2 ≤ beta := by nlinarith only [mul_nonneg hβ.le (show 0 ≤ 1-beta by linarith)]
    linarith only [hh,hbSmall,show 0 ≤ a by norm_num [a]]
  have hb2b : beta^2 ≤ beta := by
    nlinarith only [mul_nonneg hβ.le (show 0 ≤ 1-beta by linarith)]
  obtain ⟨T,hT,hNative⟩ := nativeUpperDensity_bound (eta := a/20) (by norm_num [a]) (half_pos hepsilon)
  let M : ℕ := 2 * ⌊1 / (a / (227 / 50))⌋₊ ^ 6
  have hcentre := eventually_powerLog_le_singularNormalization
    ((M : ℝ) / Real.log 2) 0 1 (by norm_num) reserve hreserve
  have hmean := eventually_cell_gammaSevenEightTheta_upper E heta j hordinary integralError hi hshort
  refine ⟨beta,hβ,hbM,hβ8,hb2,hbLevel,?_⟩
  filter_upwards [eventually_ge_atTop (max 4 (max N₀ T)),hmean,hcentre] with N hNall hmean hc
  intro he Q S D
  have hN4 := (le_max_left 4 _).trans hNall
  have hNN₀ := (le_max_left N₀ T).trans ((le_max_right 4 _).trans hNall)
  have hNT := (le_max_right N₀ T).trans ((le_max_right 4 _).trans hNall)
  have hN : 1 < N := by omega
  have hNr : (1:ℝ) < N := by exact_mod_cast hN
  have hNpos : 0 < N := by omega
  have hlogN := Real.log_pos hNr
  have hli : 0 ≤ logarithmicIntegral N :=
    (show 0 ≤ (N:ℝ)/(2*Real.log (N:ℝ)) from by positivity).trans (box_trueLi_lower hN4)
  have hQN : Q ≤ N :=
    (Real.rpow_le_rpow_of_exponent_le hNr.le (hlevel.le.trans (by norm_num))).trans_eq (Real.rpow_one _)
  have hS : S ⊆ P5U1011JointOverlap.jointSelector N E :=
    fun _ ht => (mem_filter.mp (mem_filter.mp ht).1).1
  have huniq : Set.InjOn fullPrefix (S : Set Four) := prefix_injOn_joint.mono hS
  have hf (t : Four) (ht : t∈S) := (cell_row_bounds hN E heta j ht hprofile hshort).1
  have hU (t : Four) (ht : t∈S) : 1 < Q / (fullPrefix t:ℝ) :=
    (Real.one_lt_rpow hNr (by norm_num)).trans_le (hf t ht)
  have hD (b : ℕ) (hb : b∈D) : 1 < Q/(b:ℝ) := by
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hb
    exact hU t ht
  let P := seedRetainedPairComplement true
  let C (b : ℕ) (p : ℕ × ℕ) := cleanCount N b (b*p.1*p.2) (retainedPairActualCut true Q b p)
  let L (b : ℕ) (i : Fin 2) := literalRetainedPairComplement true N Q b i
  let bad := ∑ t∈S, ∑ i : Fin 2, ∑ q∈(L (fullPrefix t) i).filter
    (fun q => ¬(fullPrefix t*q.1*q.2).Coprime N), C (fullPrefix t) q
  have hsplit (t : Four) (ht : t∈S) (i : Fin 2) :
      (L (fullPrefix t) i).filter (fun q => (fullPrefix t*q.1*q.2).Coprime N) =
        P N Q (fullPrefix t) i := by
    ext q
    simp only [L,P,literalRetainedPairComplement,seedRetainedPairComplement,Finset.mem_filter,Finset.mem_sdiff]
    rw [retainedPair_mask_iff true N Q (fullPrefix t) i q]
    have hbc : (fullPrefix t).Coprime N := subproduct_coprime_target (hS ht) univ
    simp only [Nat.coprime_mul_iff_left]
    tauto
  have hcount : (∑ t∈S, ∑ i : Fin 2, ∑ q∈L (fullPrefix t) i, C (fullPrefix t) q) =
      (∑ b∈D, ∑ i : Fin 2, ∑ q∈P N Q b i,C b q)+bad := by
    rw [show (∑ b∈D, ∑ i : Fin 2, ∑ q∈P N Q b i,C b q) =
        ∑ t∈S, ∑ i : Fin 2, ∑ q∈P N Q (fullPrefix t) i,C (fullPrefix t) q from
      sum_image huniq]
    unfold bad
    simp only [←sum_add_distrib]
    apply sum_congr rfl
    intro t ht
    apply sum_congr rfl
    intro i _
    rw [←hsplit t ht i]
    exact (sum_filter_add_sum_filter_not (s := L (fullPrefix t) i)
      (p := fun q => (fullPrefix t*q.1*q.2).Coprime N) (C (fullPrefix t))).symm
  have hbad : bad ≤ reserve * singularNormalization N := by
    have h0 := retainedPair_centre_le hN4 he true S hS hf
    have hlog2 := Real.log_pos (by norm_num : (1:ℝ)<2)
    have hcard := (le_div_iff₀ hlog2).mpr (primeFactors_card_mul_log_two_le N hNpos)
    refine h0.trans ((mul_le_mul_of_nonneg_left hcard (Nat.cast_nonneg M)).trans ?_)
    calc
      _ = ((M:ℝ)/Real.log 2)*Real.log N := by ring
      _ ≤ _ := by simpa only [Real.rpow_zero,mul_one,pow_one] using hc
  have hpoint (t : Four) (ht : t∈S) (i : Fin 2) (q : ℕ×ℕ)
      (hq : q∈P N Q (fullPrefix t) i) :
      let b := fullPrefix t
      let m := b*q.1*q.2
      let R := Q/(m:ℝ)
      let z := movingChildCutoff Q b q
      let w := (N:ℝ)^(beta^2)
      let B := (N:ℝ)^beta
      let A := actualSmallRoughModuli (ordinaryRetainOdd R) N N w z
      let rho := actualSmallRoughRho (ordinaryRetainOdd R) N N w z B
      C b q ≤ (1+epsilon)*Theta N Q {m} (fun _=>1) +
        ∑ k∈A,rho k*primeAPError N (m*k) N := by
    intro b m R z w B A rho
    have hq' : q ∈ seedMovingPairPrimes N Q b i := (mem_sdiff.mp hq).1
    have hPair := seedMovingPairPrimes_subset (hU t ht).le i hq'
    have hbpos : 0 < b := prod_pos (fun k _ => (slots_prime (hS ht) k).pos)
    obtain ⟨hm,hmN,hR,hRN,hzfloor,hzcap,hzR,hslo,hshi⟩ :=
      movingPair_child_geometry hN hbpos hQN (hf t ht) hPair
    obtain ⟨hpw,hord⟩ := mem_filter.mp hPair
    obtain ⟨hp₁,hp₂⟩ := mem_product.mp hpw
    obtain ⟨hp₁P,_,_,_⟩ := mem_primeWindow.mp hp₁
    obtain ⟨hp₂P,_,_,hp₂hi⟩ := mem_primeWindow.mp hp₂
    have hq₂hi : (q.2:ℝ) < cutoff Q b (11/5) :=
      hp₂hi.trans_le (Real.rpow_le_rpow_of_exponent_le (hU t ht).le (by norm_num))
    have hrow := (cell_row_bounds hN E heta j ht hprofile hshort).2
    have hq₂slots (k : Fin 4) : (q.2:ℝ) < slots t k := by
      have hh : t.1.1 ≤ slots t k := (slots_strictAnti (hS ht)).antitone (Fin.le_last k)
      exact hq₂hi.trans_le (hrow.2.trans (hrow.1.trans (by exact_mod_cast hh)))
    have hzq : z ≤ (q.1:ℝ) := min_le_left _ _
    have hzq2 : z ≤ (q.2:ℝ) := hzq.trans (by exact_mod_cast hord.le)
    have hceil (l : ℕ) (hl : l.Prime) (hd : l∣m) : z ≤ (l:ℝ) := by
      rcases hl.dvd_mul.mp hd with h | h
      · rcases hl.dvd_mul.mp h with h | h
        · obtain ⟨k,_,hk⟩ := (hl.prime.dvd_finsetProd_iff (slots t)).mp h
          have hEq := (Nat.prime_dvd_prime_iff_eq hl (slots_prime (hS ht) k)).mp hk
          exact hzq2.trans ((hq₂slots k).le.trans_eq (by rw [hEq]))
        · have hEq := (Nat.prime_dvd_prime_iff_eq hl hp₁P).mp h
          simpa only [hEq] using hzq
      · have hEq := (Nat.prime_dvd_prime_iff_eq hl hp₂P).mp h
        simpa only [hEq] using hzq2
    have hwz : w≤z := (Real.rpow_le_rpow_of_exponent_le hNr.le hb2).trans hzfloor
    have hwB : w≤B := Real.rpow_le_rpow_of_exponent_le hNr.le hb2b
    have hB : 1<B := Real.one_lt_rpow hNr hβ
    have hprod : actualSmallPrimeProduct (m*N) N z = actualSmallPrimeProduct N N z := by
      have huniv : actualSmallPrimeFinset (m*N) N z = actualSmallPrimeFinset N N z := by
        ext l
        simp only [mem_actualSmallPrimeFinset]
        constructor
        · rintro ⟨hh,hl,hn,hz⟩
          exact ⟨hh,hl,fun hd=>hn (dvd_mul_of_dvd_right hd m),hz⟩
        · rintro ⟨hh,hl,hn,hz⟩
          refine ⟨hh,hl,?_,hz⟩
          intro hd
          rcases hl.dvd_mul.mp hd with hd | hd
          · exact (not_le_of_gt hz) (hceil l hl hd)
          · exact hn hd
      simp only [actualSmallPrimeProduct,huniv]
    have hnativeEq : actualSmallRosserPlusDensity (m*N) N z R =
        actualSmallRosserPlusDensity N N z R := by
      simp only [actualSmallRosserPlusDensity,actualSmallRosserSupport,actualSmallRosserPlus,hprod]
    have hsubset (k : ℕ) (hk : k∈A) : k∈actualSmallRosserSupport N N z := by
      obtain ⟨⟨u,v⟩,huv,rfl⟩ := mem_image.mp hk
      obtain ⟨hu,hv⟩ := mem_product.mp huv
      rw [nativeSupport_eq_products N N hwz]
      exact mem_image.mpr ⟨(u,v),mem_product.mpr ⟨hu,
        fixedRoughSupport_subset_primeProduct_divisors (ordinaryRetainOdd R) N N w z hv⟩,rfl⟩
    have hcop (k : ℕ) (hk : k∈A) : m.Coprime k := by
      have hsd := actualSmallRosserSupport_smallPrimeSupportedAt N N z (hsubset k hk)
      by_contra hn
      obtain ⟨l,hl,hlm,hlk⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
      exact (not_le_of_gt (hsd.2 l (Nat.mem_primeFactors.mpr ⟨hl,hlk,hsd.1⟩))) (hceil l hl hlm)
    have hweight (u : ℕ) : (if Sifted (m*N) u z then (1:ℝ) else 0) ≤ physicalDivisorSum A rho u := by
      have hh := actualSmallRoughRho_majorant (ordinaryRetainOdd R) N N w z B hB hwB hwz hzcap (u:ℤ)
      unfold actualSmallRoughIndicator at hh
      rw [←actualSmallPrimeProduct_coprime_natAbs_iff N N z hzcap (u:ℤ)] at hh
      simp only [Int.natAbs_natCast] at hh
      rw [←hprod] at hh
      have heq := coprime_native_iff (M:=m*N) (cap:=N) (n:=u) (z:=z) hzcap
      by_cases hs : Sifted (m*N) u z
      · have hc := heq.mpr hs
        rw [if_pos hc] at hh
        simpa only [if_pos hs] using hh
      · have hc : ¬(actualSmallPrimeProduct (m*N) N z).Coprime u := fun h => hs (heq.mp h)
        rw [if_neg hc] at hh
        simpa only [if_neg hs] using hh
    have hcount' : C b q ≤ (sieveCount N m (m*N) z:ℝ) := by
      have hsub : literalCarrier N m q.1 ⊆ sieveCarrier N m (m*N) z := by
        intro u hu
        obtain ⟨h₁,h₂,h₃,h₄⟩ := mem_filter.mp hu
        exact mem_filter.mpr ⟨h₁,h₂,h₃,fun l hl _ hlt=>h₄ l hl (Nat.coprime_one_right _) (hlt.trans_le hzq)⟩
      exact (cleanCount_le_literalCount N b m q.1).trans (by
        unfold literalCount sieveCount
        exact_mod_cast card_le_card hsub)
    have hNativeUpper := hNative N m N hNT he hm hmN z R (Real.log R/Real.log z)
      hzfloor hzcap hR hRN rfl hslo (hshi.trans (by norm_num))
    have hone : wuUpperCoefficient (Real.log R/Real.log z) = 1 := by
      have hs : 0 < Real.log R/Real.log z := zero_lt_two.trans_le hslo
      rw [wuUpperCoefficient,jr1965F_eq_of_le_three (show Real.log R/Real.log z ≤ 3 from hshi)]
      field_simp [hs.ne',(Real.exp_pos _).ne']
      have hz1 : 1 < z := (Real.one_lt_rpow hNr (by norm_num [a])).trans_le hzfloor
      exact div_self (mul_ne_zero (Real.log_pos hR).ne' (Real.log_pos hz1).ne')
    rw [hone,hnativeEq] at hNativeUpper
    have hden' := hden N hNN₀ he N (by simpa only [one_mul] using hwz.trans hzcap) z
      (by simpa only [one_mul] using hwz)
      (by simpa only [one_mul,Real.rpow_one] using hzcap) R hR
    simp only [one_mul] at hden'
    change physicalDensitySum A rho ≤ actualSmallRosserPlusDensity N N z R +
      epsilon/2*singularSeries N/Real.log (N:ℝ) at hden'
    have hCR : singularSeries N ≤ wuSingularSeries (m*N) := by
      rw [currentChen_singularSeries_eq_liuSingularSeries,←wuSingularSeries_eq_liu N hNpos]
      exact wuSingularSeries_le_mul hNpos hm
    have hlogR := Real.log_pos hR
    have hCRpos := (wuSingularSeries_pos (m*N) (Nat.mul_pos hm hNpos)).le
    have hratio : singularSeries N / Real.log (N:ℝ) ≤ 4*wuSingularSeries (m*N)/Real.log R := by
      calc
        _ ≤ wuSingularSeries (m*N)/Real.log (N:ℝ) := div_le_div_of_nonneg_right hCR hlogN.le
        _ ≤ wuSingularSeries (m*N)/Real.log R :=
          div_le_div_of_nonneg_left hCRpos hlogR (Real.log_le_log (zero_lt_one.trans hR) hRN)
        _ ≤ _ := div_le_div_of_nonneg_right (by linarith only [hCRpos]) hlogR.le
    have hpay := mul_le_mul_of_nonneg_left hratio (half_pos hepsilon).le
    have hdenFinal : physicalDensitySum A rho ≤ (1+epsilon)*(4*wuSingularSeries (m*N)/Real.log R) := by
      linarith only [hNativeUpper,hden',hpay,show epsilon/2*singularSeries N/Real.log (N:ℝ) =
        (epsilon/2)*(singularSeries N/Real.log (N:ℝ)) by ring]
    calc
      _ ≤ (sieveCount N m (m*N) z:ℝ) := hcount'
      _ ≤ logarithmicIntegral N/(Nat.totient m:ℝ)*physicalDensitySum A rho +
          ∑ k∈A,rho k*primeAPError N (m*k) N := by
        rw [←physicalPrimeSum_eq_density_add_remainder N m A rho hcop,
          sieveCount_eq_prime_indicator_sum]
        exact sum_le_sum (fun u _=>hweight ((N-u)/m))
      _ ≤ logarithmicIntegral N/(Nat.totient m:ℝ)*
          ((1+epsilon)*(4*wuSingularSeries (m*N)/Real.log R)) +
          ∑ k∈A,rho k*primeAPError N (m*k) N :=
        add_le_add (mul_le_mul_of_nonneg_left hdenFinal (div_nonneg hli (Nat.cast_nonneg _))) le_rfl
      _ = _ := by
        simp only [Theta,sum_singleton,one_mul,R,div_eq_mul_inv,mul_inv_rev]
        ring
  have hnative : (∑ b∈D, ∑ i : Fin 2, ∑ q∈P N Q b i,C b q) ≤
      (1+epsilon)*seedPairTheta P N Q D + seedRetainedMovingPresievedAP N Q D beta := by
    simp only [seedPairTheta,seedRetainedMovingPresievedAP,P,Finset.mul_sum,←Finset.sum_add_distrib]
    apply sum_le_sum
    intro b hb
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hb
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro q hq
    exact hpoint t ht i q hq
  have hsplitTheta := retainedPairTheta_split true N Q D hD
  simp only [if_true] at hsplitTheta
  have hTheta : seedPairTheta P N Q D ≤
      ((∑ i : Fin 2, manuscriptWSeedMovingPairIntegral i)+integralError)*Theta N Q D (fun _=>1) -
        seedExtractedPairMass true N Q D := by
    apply le_sub_iff_add_le.mpr
    exact hsplitTheta.trans_le hmean
  have hTheta' := mul_le_mul_of_nonneg_left hTheta (show 0≤1+epsilon by linarith)
  have hmove := sum_le_sum (s:=S) (fun t ht =>
    sum_le_sum (s:=(univ : Finset (Fin 2))) (fun i _ =>
      moving_remainder_le_retained (N:=N) (hU t ht) i))
  change (∑ t∈S,∑ i : Fin 2,movingRemainder N Q (fullPrefix t) i) ≤
    ∑ t∈S,∑ i : Fin 2,∑ q∈L (fullPrefix t) i,C (fullPrefix t) q at hmove
  rw [hcount] at hmove
  exact hmove.trans (by linarith only [hnative,hbad,hTheta'])

end
end ImbalancedChen.P5Z.U1011OriginalSameQSeed
