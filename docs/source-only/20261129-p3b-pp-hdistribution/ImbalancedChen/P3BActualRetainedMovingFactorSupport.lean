import ImbalancedChen.P3BActualRetainedMovingPresievedLong
import ImbalancedChen.P5ZU1011OriginalW16NearCapFactors
import Batteries.Tactic.OpenPrivate

/-! Original marked-state square extension on the actual retained moving
pair. The ordinary residual level is Q/(b*p*r), not the old fixed-box
residual. Keep the beta divisor separate from the rough vector. -/
namespace ImbalancedChen.P5Z.U1011OriginalSameQSeed
noncomputable section
open Classical Finset U11Integral Wu2008DoubleSieve
open scoped BigOperators
open U1011OriginalFifteenNativeGridCells U1011OriginalSixteenArithmeticProducts
open U1011OriginalSixteenPolicyBank U1011OriginalSixteenPolicyBank.BoxCertificates
open U1011OriginalSixteenStaticCellWinner (chosenTag)
open U1011OriginalSixteenStaticNativeCompiler (boxPolicy boxPolicy_certificate)
open U1011OriginalSixteenNearCapBoxProfiles
open U1011OriginalSixteenJointNearCapCompiler (ordinaryTuples rowZ)
open U1011OriginalW16AttachedWellSupport (specified specified_product)
open U1011OriginalSixteenArithmeticEligibility
open private attach_square_support from ImbalancedChen.P5ZU1011OriginalW16AttachedWellSupport
open P2EnhancedTwentyOneSameQWeighted (cutoff)
open P5U6CausalLevelGeometry (a)
open P5U1011JointOverlap
open OriginalOrdinaryCommonBetaModel OriginalOrdinaryResidualArithmeticFactor
open MathlibNt.SieveTheory.LiLiuPrereqWFBoxAllocation
open MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
open private movingChildCutoff movingPair_child_geometry from ImbalancedChen.P5ZU1011OriginalSameQSeedMovingPairs

set_option maxHeartbeats 1000000 in
/-- Each nonzero coefficient of the literal retained moving AP sum
produces its original six marked slots followed by the actual sorted
rough divisor. Both full and inherited selected square support hold
at the original box run level. The beta divisor is the actual separate
small attachment, not a new rough slot. -/
theorem actual_retained_moving_rough_support {n N k : ℕ} (hN : 1 < N)
    {E : ℕ × ℕ → Prop} {eta : ℚ} (heta : 0 < eta) (j : Grid n)
    (hordinary : chosenTag (gridBox n j) ≠ 0) {t : Four}
    (ht : t ∈ (ordinaryTuples n N E).filter (fun u => coordinates N u ∈ cell n j))
    (i : Fin 2) (q : ℕ × ℕ) (beta : ℝ) :
    let B := gridBox n j
    let p := boxPolicy B
    let level := (nu p B eta : ℝ) - 20 * (delta p B eta : ℝ)
    let Q := (N : ℝ) ^ level
    let b := fullPrefix t
    let m := b*q.1*q.2
    let z := movingChildCutoff Q b q
    let R := Q/(m:ℝ)
    let w := (N:ℝ)^(beta^2)
    let Bsmall := (N:ℝ)^beta
    let D := (N:ℝ)^((nu p B eta:ℝ)-2*(delta p B eta:ℝ))
    level - (∑ i : Fin 4, (B.lo i : ℝ)) ≤ (11 / 5 : ℝ) * (cutoffExponent p B eta : ℝ) →
    q ∈ seedRetainedPairComplement true N Q b i →
    actualSmallRoughRho (ordinaryRetainOdd R) N N w z Bsmall k ≠ 0 →
    ∃ e ∈ actualSmallRosserSupport N N w,
      ∃ d ∈ fixedRoughSupport (ordinaryRetainOdd R) N N w z,
        k=e*d ∧ (e:ℝ)<Bsmall ∧
        actualSmallRoughRho (ordinaryRetainOdd R) N N w z Bsmall k =
          roughWeight N N w z R d * commonSmallWeight N N w z R Bsmall d e ∧
        let tail := [q.2,q.1]++d.primeFactorsList.reverse
        tail.prod=q.2*q.1*d ∧
        (∀ r∈tail, Nat.Prime r ∧ (r:ℝ)<rowZ p B eta N) ∧
        actualDwellSupport D (specified t++tail) ∧
        (specified t++tail).prod=m*d ∧
        (p.val < 15 → ∀ r : Fin 4, ¬Selected p r →
          (selectedProduct p t:ℝ)*(earlierRemainderProduct p r t:ℝ)*(slots t r:ℝ)^2≤D) ∧
        (∀ r : ℕ, (hr : r<tail.length) →
          (b:ℝ)*((tail.take r).map (fun v : ℕ => (v:ℝ))).prod*(tail[r]:ℝ)^2≤Q) := by
  intro B p level Q b m z R w Bsmall D hshort hq hk
  have hn : (1:ℝ)<N := by exact_mod_cast hN
  have hs : t∈P5U1011JointOverlap.jointSelector N E :=
    (mem_filter.mp (mem_filter.mp ht).1).1
  have hbp : 0<b := prod_pos (fun i _ => slots_pos hs i)
  have hbr : (0:ℝ)<b := by exact_mod_cast hbp
  obtain ⟨hprofile,hlevel⟩ := cell_level_bounds heta j hordinary
  have hrow := cell_row_bounds hN E heta j ht hprofile hshort
  let U := Q/(b:ℝ)
  have hU : 1<U := (Real.one_lt_rpow hn (by norm_num)).trans_le hrow.1
  have hQN : Q≤N := (Real.rpow_le_rpow_of_exponent_le hn.le
    (hlevel.le.trans (by norm_num))).trans_eq (Real.rpow_one _)
  have hp := (mem_sdiff.mp hq).1
  have hp' := seedMovingPairPrimes_subset hU.le i hp
  obtain ⟨hm,hmN,hR,hRN,hzfloor,hzcap,hzR,hslo,hshi⟩ :=
    movingPair_child_geometry hN hbp hQN hrow.1 hp'
  have hR' : 1<R := hR
  obtain ⟨hw,horder⟩ := mem_filter.mp hp
  obtain ⟨hp1,hp2⟩ := mem_product.mp hw
  obtain ⟨h1P,_,_,h1hi⟩ := mem_primeWindow.mp hp1
  have h2P : q.2.Prime := (mem_primeWindow.mp (mem_product.mp (mem_filter.mp hp').1).2).1
  have h2hi : (q.2:ℝ) < U^(10/29:ℝ) := by
    have hh := (mem_primeWindow.mp (mem_product.mp (mem_filter.mp hp').1).2).2.2.2
    change (q.2:ℝ) < U^(1/(29/10:ℝ)) at hh
    simpa only [show 1/(29/10:ℝ)=10/29 by norm_num] using hh
  have h1hi' : (q.1:ℝ) < U^(100/353:ℝ) := by
    change (q.1:ℝ) < U^(1/(353/100:ℝ)) at h1hi
    simpa only [show 1/(353/100:ℝ)=100/353 by norm_num] using h1hi
  have h1sq : (q.1:ℝ)^2≤U^(200/353:ℝ) := by
    calc
      _ ≤ (U^(100/353:ℝ))^2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) h1hi'.le 2
      _ = _ := by rw [←Real.rpow_natCast,←Real.rpow_mul (zero_lt_one.trans hU).le]; norm_num
  have h2sq : (q.2:ℝ)^2≤U := by
    calc
      _ ≤ (U^(10/29:ℝ))^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h2hi.le 2
      _ = U^(20/29:ℝ) := by rw [←Real.rpow_natCast,←Real.rpow_mul (zero_lt_one.trans hU).le]; norm_num
      _ ≤ U^1 := Real.rpow_le_rpow_of_exponent_le hU.le (by norm_num)
      _ = _ := Real.rpow_one _
  have hpairSq : (q.2:ℝ)*(q.1:ℝ)^2≤U := by
    calc
      _ ≤ U^(10/29:ℝ)*U^(200/353:ℝ) :=
        mul_le_mul h2hi.le h1sq (by positivity) (by positivity)
      _ = U^(10/29+200/353:ℝ) := (Real.rpow_add (zero_lt_one.trans hU) _ _).symm
      _ ≤ U^1 := Real.rpow_le_rpow_of_exponent_le hU.le (by norm_num)
      _ = _ := Real.rpow_one _
  have hpair : actualDwellSupport U [q.2,q.1] := by
    intro r hr
    have hr' : r<2 := by simpa using hr
    interval_cases r
    · simpa using h2sq
    · simpa using hpairSq
  obtain ⟨e,he,d,hd,hkprod,heB,hdc⟩ :=
    actualSmallRoughRho_ne_zero_factors (ordinaryRetainOdd R) N N w z Bsmall hk
  rw [ordinary_rough_coefficient N N w z R hR' d] at hdc
  have hactive := upperWeight_active hdc
  have hsf := fixedRoughSupport_squarefree (ordinaryRetainOdd R) N N w z hd
  have hprod : (d.primeFactorsList.reverse).prod=d := by
    rw [List.prod_reverse,Nat.prod_primeFactorsList]
    exact hsf.ne_zero
  have hge : (d.primeFactorsList.reverse).Pairwise (·≥·) := (Nat.primeFactorsList_sorted d).reverse.pairwise
  have hnd : (d.primeFactorsList.reverse).Nodup := List.nodup_reverse.mpr hsf.nodup_primeFactorsList
  have hgt : (d.primeFactorsList.reverse).Pairwise (·>·) := by
    apply List.pairwise_iff_getElem.mpr
    intro s t hs ht hst
    have hle := (List.pairwise_iff_getElem.mp hge) s t hs ht hst
    have hne := (List.pairwise_iff_getElem.mp hnd) s t hs ht hst
    omega
  have hrest : actualDwellSupport R (d.primeFactorsList.reverse) := by
    apply Part3.ActualCompactAllRankSupport.upper_set_dwell_support _ 
      (fun r hr=>Nat.prime_of_mem_primeFactorsList (List.mem_reverse.mp hr)) hgt
    simpa only [List.toFinset_reverse,Nat.toFinset_factors] using hactive.2.2
  let tail := [q.2,q.1]++d.primeFactorsList.reverse
  have htailProd : tail.prod=q.2*q.1*d := by
    simp only [tail,List.prod_append,List.prod_cons,List.prod_nil,mul_one,hprod]
  have hpairBudget : (([q.2,q.1] : List ℕ).prod:ℝ)*R≤U := by
    have h1 : (q.1:ℝ)>0 := by exact_mod_cast h1P.pos
    have h2 : (q.2:ℝ)>0 := by exact_mod_cast h2P.pos
    change _ * (Q/((b*q.1*q.2:ℕ):ℝ))≤Q/(b:ℝ)
    simp only [List.prod_cons,List.prod_nil,mul_one,Nat.cast_mul]
    apply le_of_eq
    field_simp [hbr.ne',h1.ne',h2.ne']
  have htail : actualDwellSupport U tail :=
    attach_square_support _ _ hpair hrest hpairBudget
  have hq2Z : (q.2:ℝ)<rowZ p B eta N := by
    calc
      _ < U^(10/29:ℝ) := h2hi
      _ ≤ cutoff Q b (11/5) := Real.rpow_le_rpow_of_exponent_le hU.le (by norm_num)
      _ ≤ _ := hrow.2.2
  have hq1Z : (q.1:ℝ)<rowZ p B eta N := lt_trans (by exact_mod_cast horder) hq2Z
  have htailPrime (r : ℕ) (hr : r∈tail) : Nat.Prime r ∧ (r:ℝ)<rowZ p B eta N := by
    rcases List.mem_append.mp hr with hh | hh
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hh
      rcases hh with rfl|rfl
      · exact ⟨h2P,hq2Z⟩
      · exact ⟨h1P,hq1Z⟩
    · have hmem : r∈d.primeFactors := by
        have hh' : r∈d.primeFactorsList := List.mem_reverse.mp hh
        simpa only [←Nat.toFinset_factors,List.mem_toFinset] using hh'
      have hdata := (mem_roughPrimeUniverse.mp (fixedRoughSupport_primeFactors_mem
        (ordinaryRetainOdd R) N N w z hd hmem)).2
      exact ⟨hdata.1,hdata.2.2.2.trans_le ((show z≤(q.1:ℝ) from min_le_left _ _).trans hq1Z.le)⟩
  have htest := (boxPolicy_certificate B hordinary).2
  have hvalid : B.Valid := gridBox_valid n j
  have hpositive : 0<B.lo 3 := gridBox_lower_positive n j 3
  have hbox : coordinates N t∈B.region :=
    cell_subset_closed_box n j (mem_filter.mp ht).2
  have hδ : (0:ℝ)<(delta p B eta:ℝ) := by
    exact_mod_cast (rational_parameters p B eta hvalid hpositive htest heta).2.2.1
  have hQD : Q≤D := Real.rpow_le_rpow_of_exponent_le hn.le (by linarith)
  have hMargins := whole_box_nearcap_margins p B eta hvalid hpositive htest heta (coordinates N t) hbox
  have hOld (r : Fin 4) : (prefixProduct r t:ℝ)*(slots t r:ℝ)^2≤D := by
    rw [←fullSquare_rpow hN hs r]
    exact Real.rpow_le_rpow_of_exponent_le hn.le (by linarith only [hMargins.2.2.2.1 r,hδ])
  have hfull : actualDwellSupport D (specified t) := by
    intro r hr
    have hr4 : r < 4 := by simpa only [specified,List.length_cons,List.length_nil] using hr
    interval_cases r
    · simpa [specified,prefixProduct,prefixIndices,Finset.prod_filter,Fin.prod_univ_succ] using hOld 0
    · simpa [specified,prefixProduct,prefixIndices,Finset.prod_filter,Fin.prod_univ_succ] using hOld 1
    · simpa [specified,prefixProduct,prefixIndices,Finset.prod_filter,Fin.prod_univ_succ] using hOld 2
    · simpa [specified,prefixProduct,prefixIndices,Finset.prod_filter,Fin.prod_univ_succ] using hOld 3
  have hfullBudget : ((specified t).prod:ℝ)*U≤D := by
    rw [specified_product]
    change (b:ℝ)*(Q/(b:ℝ))≤D
    rw [mul_div_cancel₀ _ hbr.ne']
    exact hQD
  refine ⟨e,he,d,hd,hkprod,heB,?_,htailProd,htailPrime,attach_square_support _ _ hfull htail hfullBudget,?_,?_,?_⟩
  · rw [hkprod]
    exact presieved_coefficient_value hR' he hd
  · rw [List.prod_append,specified_product,htailProd]
    change b*(q.2*q.1*d)=m*d
    dsimp [m]
    ring
  · intro hp15 r hr
    have hsel : ∀ r : Fin 4, ¬Selected p r →
        selectedSquare p r (coordinates N t)+64*(delta p B eta:ℝ)≤(nu p B eta:ℝ) := by
      simpa only [if_pos hp15] using hMargins.2.2.2.2
    rw [←selectedSquare_rpow hN hs p r]
    exact Real.rpow_le_rpow_of_exponent_le hn.le (by linarith only [hsel r hr,hδ])
  · intro r hr
    have hh := mul_le_mul_of_nonneg_left (htail r hr) hbr.le
    change (b:ℝ)*(((tail.take r).map (fun v : ℕ => (v:ℝ))).prod*(tail[r]:ℝ)^2)≤(b:ℝ)*U at hh
    rw [show (b:ℝ)*U = Q by dsimp [U]; field_simp [hbr.ne']] at hh
    simpa only [mul_assoc] using hh

end
end ImbalancedChen.P5Z.U1011OriginalSameQSeed
