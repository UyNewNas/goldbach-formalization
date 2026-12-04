import ImbalancedChen.P3BActualRetainedMovingPresievedUpper

/-! Classical short-modulus payment for the actual attached moving-pair
complement, and return to the existing F086 count consumer. -/
namespace ImbalancedChen.P5Z.U1011OriginalSameQSeed
noncomputable section
open Classical Finset Filter U11Integral Wu2008DoubleSieve
open scoped BigOperators Topology
open U1011OriginalFifteenNativeGridCells U1011OriginalSixteenArithmeticProducts
open U1011OriginalSixteenPolicyBank U1011OriginalSixteenPolicyBank.BoxCertificates
open U1011OriginalSixteenStaticCellWinner (chosenTag)
open U1011OriginalSixteenStaticNativeCompiler (boxPolicy)
open U1011OriginalSixteenNearCapBoxProfiles
open U1011OriginalSixteenJointNearCapCompiler (ordinaryTuples)
open P2EnhancedTwentyOneSameQWeighted (cutoff Theta)
open P5U6CausalLevelGeometry (a prime_prefix_count_le manuscriptWSeedMovingPairIntegral)
open OriginalOrdinaryCommonBetaModel
open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418
open MathlibNt.SieveTheory.LiuWeight (panModulusCutoff)
open private movingChildCutoff from ImbalancedChen.P5ZU1011OriginalSameQSeedMovingPairs
open private movingRemainder from ImbalancedChen.P5ZU1011OriginalSameQSeedFeedbackCounts

/-- Cut on the complete physical modulus, after attaching the common
beta weight. Exactly the same coefficient as the preceding count bound. -/
def seedRetainedMovingPresievedAPPart (N : ℕ) (Q : ℝ) (D : Finset ℕ)
    (beta : ℝ) (keep : ℕ → Prop) [DecidablePred keep] : ℝ :=
  ∑ b ∈ D, ∑ i : Fin 2, ∑ p ∈ seedRetainedPairComplement true N Q b i,
    let m := b * p.1 * p.2
    let z := movingChildCutoff Q b p
    let L := Q / (m : ℝ)
    let w := (N : ℝ) ^ (beta ^ 2)
    let B := (N : ℝ) ^ beta
    ∑ d ∈ actualSmallRoughModuli (ordinaryRetainOdd L) N N w z,
      if keep (m*d) then
        actualSmallRoughRho (ordinaryRetainOdd L) N N w z B d * primeAPError N (m*d) N
      else 0

def seedRetainedMovingPresievedLong (N : ℕ) (Q : ℝ) (D : Finset ℕ)
    (beta X : ℝ) : ℝ :=
  seedRetainedMovingPresievedAPPart N Q D beta (fun m => panModulusCutoff N X < m)

private theorem seedRetainedMovingPresievedAP_split (N : ℕ) (Q : ℝ) (D : Finset ℕ)
    (beta : ℝ) (X : ℕ) :
    seedRetainedMovingPresievedAP N Q D beta =
      seedRetainedMovingPresievedAPPart N Q D beta (fun m => m ≤ X) +
        seedRetainedMovingPresievedAPPart N Q D beta (fun m => X < m) := by
  simp only [seedRetainedMovingPresievedAP,seedRetainedMovingPresievedAPPart,←sum_add_distrib]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro p _
  apply sum_congr rfl
  intro d _
  by_cases h : b*p.1*p.2*d ≤ X
  · simp [h,not_lt_of_ge h]
  · simp [h,lt_of_not_ge h]

set_option maxHeartbeats 1500000 in
/-- BV pays the actual attached short sum. The bound is uniform in the
common beta and the deletion mask; the six large marks control the
physical-modulus fibre multiplicity. -/
theorem exists_cell_moving_retained_presieved_short_paid {n : ℕ} (E : ℕ × ℕ → Prop)
    {eta : ℚ} (heta : 0 < eta) (j : Grid n) (hordinary : chosenTag (gridBox n j) ≠ 0)
    (reserve : ℝ) (hreserve : 0 < reserve) :
    let B := gridBox n j
    let p := boxPolicy B
    let level := (nu p B eta : ℝ) - 20 * (delta p B eta : ℝ)
    level - (∑ i : Fin 4, (B.lo i : ℝ)) ≤ (11 / 5 : ℝ) * (cutoffExponent p B eta : ℝ) →
    ∃ X : ℝ, 0 < X ∧ ∀ᶠ N : ℕ in atTop, ∀ beta : ℝ,
      let Q := (N : ℝ) ^ level
      let S := (ordinaryTuples n N E).filter (fun t => coordinates N t ∈ cell n j)
      let D := S.image fullPrefix
      |seedRetainedMovingPresievedAPPart N Q D beta
        (fun m => m ≤ panModulusCutoff N X)| ≤ reserve * singularNormalization N := by
  intro B p level hshort
  obtain ⟨X,hX,C,hC,hBV⟩ := richert418 (3:ℝ) (by norm_num)
  let multiplicity : ℕ := 2 * ⌊1 / (a / (227 / 50))⌋₊ ^ 6
  let M : ℝ := (multiplicity : ℝ) + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hlogTop : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hprofile := (cell_level_bounds heta j hordinary).1
  refine ⟨X,hX,?_⟩
  filter_upwards [hBV,hlogTop.eventually (eventually_ge_atTop (1:ℝ)),
    eventually_logSaving_le_singularNormalization (M*C) (mul_nonneg hM.le hC.le) 3 le_rfl reserve hreserve,
    eventually_ge_atTop (2:ℕ)] with N hBVN hlog hpaid hN2
  intro beta Q S D
  have hN : 1 < N := by omega
  have hNr : (1:ℝ) ≤ N := by exact_mod_cast hN.le
  let x := panModulusCutoff N X
  have hxN : x ≤ N := by
    apply Nat.floor_le_of_le
    exact (div_le_self (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.one_le_rpow hlog hX.le)).trans
      (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hNr (by norm_num : (1/2:ℝ) ≤ 1))
  have hselector : S ⊆ P5U1011JointOverlap.jointSelector N E :=
    (filter_subset _ _).trans (filter_subset _ _)
  have huniq := prefix_injOn_joint.mono (show (S : Set Four) ⊆ _ from hselector)
  let labels : Finset PairLabel :=
    S.sigma fun t => (univ : Finset (Fin 2)).sigma fun i =>
      seedRetainedPairComplement true N Q (fullPrefix t) i
  have hlabelData (u : PairLabel) (hu : u∈labels) :
      u.1∈S ∧ u.2.2∈seedMovingPairPrimes N Q (fullPrefix u.1) u.2.1 := by
    obtain ⟨ht,hh⟩ := mem_sigma.mp hu
    exact ⟨ht,(mem_sdiff.mp (mem_sigma.mp hh).2).1⟩
  have hfloor (u : PairLabel) (hu : u∈labels) (i : Fin 6) :
      (pairSlot u i).Prime ∧ (N:ℝ)^(a/(227/50)) ≤ (pairSlot u i:ℝ) := by
    obtain ⟨ht,hp⟩ := hlabelData u hu
    have hf := (cell_row_bounds hN E heta j ht hprofile hshort).1
    have hU : 1 < Q / (fullPrefix u.1:ℝ) :=
      (Real.one_lt_rpow (by exact_mod_cast hN) (by norm_num)).trans_le hf
    exact pairSlot_prime_floor hN (hselector ht) hf (seedMovingPairPrimes_subset hU.le _ hp) i
  have hprefix_pos (u : PairLabel) (hu : u∈labels) : 0 < pairModulus u := by
    rw [←pairModulus_eq_prod]
    exact prod_pos (fun i _ => (hfloor u hu i).1.pos)
  have hprefix_cop (u : PairLabel) (hu : u∈labels) : (pairModulus u).Coprime N := by
    obtain ⟨ht,hp⟩ := hlabelData u hu
    obtain ⟨hw,_⟩ := mem_filter.mp hp
    obtain ⟨h₁,h₂⟩ := mem_product.mp hw
    have hc₁ := (mem_primeWindow.mp h₁).2.1
    have hc₂ : u.2.2.2.Coprime N := by
      have hf := (cell_row_bounds hN E heta j ht hprofile hshort).1
      have hU : 1 < Q/(fullPrefix u.1:ℝ) :=
        (Real.one_lt_rpow (by exact_mod_cast hN) (by norm_num)).trans_le hf
      have hs := seedMovingPairPrimes_subset hU.le u.2.1 hp
      exact (mem_primeWindow.mp (mem_product.mp (mem_filter.mp hs).1).2).2.1
    exact ((subproduct_coprime_target (hselector ht) univ).mul_left hc₁).mul_left hc₂
  let w := (N:ℝ)^(beta^2)
  let L := (N:ℝ)^beta
  let cut (u : PairLabel) := movingChildCutoff Q (fullPrefix u.1) u.2.2
  let R (u : PairLabel) := Q/(pairModulus u:ℝ)
  let support (u : PairLabel) := actualSmallRoughModuli (ordinaryRetainOdd (R u)) N N w (cut u)
  let coeff (u : PairLabel) := actualSmallRoughRho (ordinaryRetainOdd (R u)) N N w (cut u) L
  let modulus (v : Σ _ : PairLabel, ℕ) := pairModulus v.1*v.2
  let A := labels.sigma support
  let F := A.filter (fun v => modulus v ≤ x)
  let T := F.image modulus
  let f (v : Σ _ : PairLabel, ℕ) := coeff v.1 v.2 * primeAPError N (modulus v) N
  have hmod (m : ℕ) (hm : m∈T) : 0 < m ∧ m ≤ x ∧ m.Coprime N := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hm
    obtain ⟨hvA,hvX⟩ := mem_filter.mp hv
    obtain ⟨hvJ,hvK⟩ := mem_sigma.mp hvA
    have hk := actualSmallRoughModuli_squarefree (ordinaryRetainOdd (R v.1)) N N w (cut v.1) hvK
    have hc := actualSmallRoughModuli_coprime_target (ordinaryRetainOdd (R v.1)) N N w (cut v.1) hvK
    exact ⟨Nat.mul_pos (hprefix_pos v.1 hvJ) (Nat.pos_of_ne_zero hk.ne_zero),hvX,
      (hprefix_cop v.1 hvJ).mul_left hc⟩
  have hmass (m : ℕ) (hm : m∈T) :
      (∑ v∈F.filter (fun v=>modulus v=m), |coeff v.1 v.2|) ≤ M := by
    let G := F.filter (fun v=>modulus v=m)
    have hlabel (v : Σ _ : PairLabel, ℕ) (hv : v∈G) : v.1∈labels :=
      (mem_sigma.mp (mem_filter.mp (mem_filter.mp hv).1).1).1
    have hfull (v : Σ _ : PairLabel, ℕ) (hv : v∈G) : pairModulus v.1*v.2=m :=
      (mem_filter.mp hv).2
    have hinj : Set.InjOn (fun v : Σ _ : PairLabel, ℕ => v.1) (G : Set (Σ _ : PairLabel, ℕ)) := by
      intro v hv u hu h
      change v.1 = u.1 at h
      have hk : v.2=u.2 := by
        apply Nat.eq_of_mul_eq_mul_left (hprefix_pos v.1 (hlabel v hv))
        rw [hfull v hv,h,hfull u hu]
      exact Sigma.ext h (heq_of_eq hk)
    have hG : G.card ≤ multiplicity := by
      rw [←card_image_of_injOn hinj]
      apply prime_prefix_count_le hN (hmod m hm).1 ((hmod m hm).2.1.trans hxN)
        (by norm_num [a]) _ pairModulus (fun u=>u.2.1) pairSlot pairModulus_eq_prod
      · intro j k hj hk ht hs
        exact pairLabel_eq_of_tag_slot ht hs
      · intro u hu
        obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
        exact hfloor _ (hlabel v hv)
      · intro u hu
        obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
        rw [←hfull v hv]
        exact dvd_mul_right _ _
    calc
      _ ≤ ∑ _v∈G,(1:ℝ) :=
        sum_le_sum (fun v _=>actualSmallRoughRho_abs_le_one _ _ _ _ _ _ _)
      _ = (G.card:ℝ) := by simp
      _ ≤ M := (show (G.card:ℝ) ≤ multiplicity by exact_mod_cast hG).trans
        (le_add_of_nonneg_right zero_le_one)
  have hmaps (v : Σ _ : PairLabel, ℕ) (hv : v∈F) : modulus v∈T := mem_image_of_mem _ hv
  have hsum : (∑ v∈F,f v) =
      seedRetainedMovingPresievedAPPart N Q D beta (fun m=>m≤x) := by
    rw [show F = A.filter (fun v => modulus v ≤ x) from rfl, Finset.sum_filter]
    simp only [A,f,modulus,labels,Finset.sum_sigma,support,coeff,w,L,R,cut,
      seedRetainedMovingPresievedAPPart,pairModulus,D,Finset.sum_image huniq]; rfl
  change |seedRetainedMovingPresievedAPPart N Q D beta (fun m=>m≤x)| ≤ _
  rw [←hsum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [←sum_fiberwise_of_maps_to hmaps (fun v=>|f v|)]
  calc
    _ ≤ ∑ m∈T,M*primeAPPrefixMaxError N m := by
      apply sum_le_sum
      intro m hm
      have hfactor : (∑ v∈F.filter (fun v=>modulus v=m),|f v|) =
          (∑ v∈F.filter (fun v=>modulus v=m),|coeff v.1 v.2|)*|primeAPError N m N| := by
        rw [sum_mul]
        exact sum_congr rfl (fun v hv=>by simp only [f,abs_mul,(mem_filter.mp hv).2])
      rw [hfactor]
      exact mul_le_mul (hmass m hm)
        (abs_primeAPError_le_prefix N m hpaid.1 (hmod m hm).1 (hmod m hm).2.2.symm)
        (abs_nonneg _) hM.le
    _ ≤ M*∑ m∈Icc 1 x,primeAPPrefixMaxError N m := by
      rw [←mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
        (fun m hm=>mem_Icc.mpr ⟨(hmod m hm).1,(hmod m hm).2.1⟩)
        (fun m _ _=>primeAPPrefixMaxError_nonneg N m)) hM.le
    _ ≤ M*(C*(N:ℝ)/Real.log (N:ℝ)^(3:ℝ)) :=
      mul_le_mul_of_nonneg_left (hBVN hpaid.1) hM.le
    _ = M*C*(N:ℝ)/Real.log (N:ℝ)^(3:ℕ) := by rw [Real.rpow_ofNat]; ring
    _ ≤ _ := hpaid.2

/-- The actual F086 moving complement now needs only its attached long
signed AP term. The native long sum is not a premise. -/
theorem exists_cell_moving_retained_presieved_upper_long {n : ℕ} (E : ℕ × ℕ → Prop)
    {eta : ℚ} (heta : 0 < eta) (j : Grid n) (hordinary : chosenTag (gridBox n j) ≠ 0)
    (epsilon integralError reserve betaMax : ℝ)
    (hepsilon : 0 < epsilon) (hi : 0 < integralError) (hreserve : 0 < reserve) (hbetaMax : 0 < betaMax) :
    let B := gridBox n j
    let p := boxPolicy B
    let level := (nu p B eta : ℝ) - 20 * (delta p B eta : ℝ)
    level - (∑ i : Fin 4, (B.lo i : ℝ)) ≤ (11 / 5 : ℝ) * (cutoffExponent p B eta : ℝ) →
    ∃ beta : ℝ, 0 < beta ∧ beta < betaMax ∧ beta < 1/8 ∧ beta^2 ≤ a/20 ∧
      level + beta < 153/256 ∧ ∃ X : ℝ, 0 < X ∧ ∀ᶠ N : ℕ in atTop, Even N →
      let Q := (N : ℝ) ^ level
      let S := (ordinaryTuples n N E).filter (fun t => coordinates N t ∈ cell n j)
      let D := S.image fullPrefix
      (∑ t ∈ S, ∑ i : Fin 2, movingRemainder N Q (fullPrefix t) i) ≤
      (1 + epsilon) * (((∑ i : Fin 2, manuscriptWSeedMovingPairIntegral i)
        + integralError) * Theta N Q D (fun _ => 1) - seedExtractedPairMass true N Q D) +
        seedRetainedMovingPresievedLong N Q D beta X + reserve * singularNormalization N := by
  intro B p level hshort
  obtain ⟨beta,hbeta,hbMax,hb8,hb2,hbLevel,hupper⟩ :=
    exists_cell_moving_retained_presieved_upper E heta j hordinary epsilon integralError (reserve/2) betaMax
      hepsilon hi (half_pos hreserve) hbetaMax hshort
  obtain ⟨X,hX,hshortPaid⟩ := exists_cell_moving_retained_presieved_short_paid E heta j hordinary
    (reserve/2) (half_pos hreserve) hshort
  refine ⟨beta,hbeta,hbMax,hb8,hb2,hbLevel,X,hX,?_⟩
  filter_upwards [hupper,hshortPaid] with N hu hp
  intro he Q S D
  have hu' := hu he
  have hp' := hp beta
  dsimp only at hu' hp'
  rw [seedRetainedMovingPresievedAP_split N Q D beta (panModulusCutoff N X)] at hu'
  change _ ≤ _ + seedRetainedMovingPresievedAPPart N Q D beta
    (fun m=>panModulusCutoff N X < m) + reserve*singularNormalization N
  linarith only [hu',(abs_le.mp hp').2]

end
end ImbalancedChen.P5Z.U1011OriginalSameQSeed
